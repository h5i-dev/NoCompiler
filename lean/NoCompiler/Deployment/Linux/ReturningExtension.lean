import NoCompiler.Deployment.Linux.SequentialFence
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux.ReturningExtension
open NoCompiler.Rel

def requests {OS : Type} (number : Word) (old added : OS → State → Outcome OS → Prop)
    (os : OS) (s : State) (out : Outcome OS) : Prop :=
  (s.reg 17 = number ∧ added os s out) ∨ (s.reg 17 ≠ number ∧ old os s out)

def resolver {OS : Type} (number : Word) (old added : OS → State → Outcome OS)
    (os : OS) (s : State) : Outcome OS :=
  if s.reg 17 = number then added os s else old os s

def machine {OS : Type} (number : Word) (img : NoCompiler.ISA.RV64.Mixed.Image)
    (perm : OS → Perm) (fetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop)
    (old added : OS → State → Outcome OS → Prop) (pick choose : OS → State → Outcome OS)
    : Config OS → Result OS → Prop :=
  SequentialFence img fetch (Step img perm fetch
    (Resolved (requests number old added) (resolver number pick choose)))

/-- Existing returning executions replay under the extended resolver.
The only intercepted requests previously stopped as unsupported. -/
theorem lift_path {OS : Type} {number : Word} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {fetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {old added : OS → State → Outcome OS → Prop} {pick choose : OS → State → Outcome OS}
    (declined : ∀ os s out, s.reg 17 = number → old os s out → out = .unsupported number)
    {s t : Execution OS}
    (path : Core.Steps
      (Execution.step (SequentialFence img fetch (Step img perm fetch (Resolved old pick))))
      Execution.running s t)
    (atEnd : t.running) :
    Core.Steps (Execution.step (machine number img perm fetch old added pick choose))
      Execution.running s t := by
  induction path with
  | refl => exact .refl _
  | step live edge tail ih =>
    have stopped {c : Config OS} {why : Stop} {finish : Execution OS}
        (rest : Core.Steps
          (Execution.step (SequentialFence img fetch (Step img perm fetch (Resolved old pick))))
          Execution.running (.stopped c why) finish) (running : finish.running) : False := by
      cases rest with
      | refl => exact running.elim
      | step impossible => exact impossible.elim
    cases edge with
    | stuck => exact (stopped tail atEnd).elim
    | @take c _ active edge =>
      cases edge with
      | fence inst exec running =>
        exact .step live (.take active (.fence inst exec running)) (ih atEnd)
      | other ordinary step =>
        cases step with
        | hardware fetch exec decoded supported step =>
          exact .step live (.take active (.other ordinary (.hardware fetch exec decoded supported step)))
            (ih atEnd)
        | @syscall out fetch exec running allowed =>
          by_cases intercepted : c.cpu.integer.reg 17 = number
          · have terminal := declined _ _ _ intercepted allowed.2
            subst out
            exact (stopped tail atEnd).elim
          · refine .step live (.take active (.other ordinary (.syscall fetch exec running ?_))) (ih atEnd)
            exact ⟨by simp only [resolver, ite_eq_right intercepted]; exact allowed.1,
              .inr ⟨intercepted, allowed.2⟩⟩

theorem return_step {OS : Type} {number : Word} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {fetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {old added : OS → State → Outcome OS → Prop} {pick choose : OS → State → Outcome OS}
    {c : Config OS}
    (numberEq : c.cpu.integer.reg 17 = number)
    (fetched : img.fetch c.cpu.integer.pc = some (.ordinary, 0x73))
    (allowed : fetch c.os c.cpu.integer.pc .ordinary)
    (alive : c.cpu.integer.exit = none)
    (selected : added c.os c.cpu.integer (choose c.os c.cpu.integer)) :
    machine number img perm fetch old added pick choose c
      (applyOutcome c (choose c.os c.cpu.integer)) := by
  have step := Step.syscall (img := img) (perm := perm) (canFetch := fetch)
    (syscall := Resolved (requests number old added) (resolver number pick choose))
    (c := c) fetched allowed alive
      ⟨by simp [resolver, numberEq], .inl ⟨numberEq, selected⟩⟩
  exact .other (step_not_fence step) step

end NoCompiler.Deployment.Linux.ReturningExtension
