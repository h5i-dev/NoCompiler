import NoCompiler.Deployment.Linux.SequentialFence
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux.RobustList
open NoCompiler.Rel

/-- Per-thread registration on an RV64 single-thread process. The address
is recorded at registration time. The return path never reads that address. -/
structure Registered (OS : Type) where
  base : OS
  head : Option Word := none

def syscallNumber : Word := 99

def reply {OS : Type} (os : Registered OS) (s : State) : Outcome (Registered OS) :=
  if s.reg Reg.a1 = 24 then
    .returned { os with head := some (s.reg Reg.a0) } ⟨0, [], [], [], []⟩ []
  else
    .returned os ⟨-(22 : Word), [], [], [], []⟩ []

private def liftOutcome {OS : Type} (old : Registered OS) :
    Outcome OS → Outcome (Registered OS)
  | .returned base effects events => .returned { old with base } effects events
  | .exited base status events => .exited { old with base } status events
  | .unsupported number => .unsupported number
  | .fault => .fault

/-- Registering a list extends an existing request relation. Exit-time
futex cleanup remains the responsibility of the enclosing process model. -/
def request {OS : Type} (base : OS → State → Outcome OS → Prop)
    (os : Registered OS) (s : State) (out : Outcome (Registered OS)) : Prop :=
  if s.reg Reg.a7 = syscallNumber then out = reply os s
  else ∃ o, base os.base s o ∧ out = liftOutcome os o

theorem request_at_registration {OS : Type} {base : OS → State → Outcome OS → Prop}
    {os : Registered OS} {s : State} {out : Outcome (Registered OS)}
    (number : s.reg Reg.a7 = syscallNumber) :
    request base os s out ↔ out = reply os s := by
  simp [request, number]

theorem valid_registration {OS : Type} {os : Registered OS} {s : State}
    (length : s.reg Reg.a1 = 24) :
    reply os s = .returned { os with head := some (s.reg Reg.a0) } ⟨0, [], [], [], []⟩ [] := by
  simp [reply, length]

/-- A pair of corresponding registration requests has the same return
value, and the only changed kernel fields are the respective list heads. -/
theorem paired_registration {OS : Type} {base : OS → State → Outcome OS → Prop}
    {l r : Registered OS} {s t : State} {out : Outcome (Registered OS)}
    (numberL : s.reg Reg.a7 = syscallNumber) (numberR : t.reg Reg.a7 = syscallNumber)
    (sizeL : s.reg Reg.a1 = 24) (sizeR : t.reg Reg.a1 = 24)
    (selected : request base l s out) :
    out = .returned { l with head := some (s.reg Reg.a0) } ⟨0, [], [], [], []⟩ [] ∧
    request base r t (.returned { r with head := some (t.reg Reg.a0) } ⟨0, [], [], [], []⟩ []) := by
  exact ⟨((request_at_registration numberL).mp selected).trans (valid_registration sizeL),
    (request_at_registration numberR).mpr (valid_registration sizeR).symm⟩

/-- Preserve existing resolver choices away from registration. -/
def resolver {OS : Type} (pick : OS → State → Outcome OS)
    (os : Registered OS) (s : State) : Outcome (Registered OS) :=
  if s.reg Reg.a7 = syscallNumber then reply os s else liftOutcome os (pick os.base s)

def attach {OS : Type} (head : Option Word) (c : Config OS) : Config (Registered OS) :=
  ⟨c.cpu, ⟨c.os, head⟩⟩

theorem lift_next {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image} {perm : OS → Perm}
    {fetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {base : OS → State → Outcome OS → Prop} {pick : OS → State → Outcome OS}
    (oldRegistration : ∀ os s o, s.reg Reg.a7 = syscallNumber → base os s o →
      o = .unsupported syscallNumber)
    {c d : Config OS} (head : Option Word)
    (step : Next (SequentialFence img fetch (Step img perm fetch (Resolved base pick))) c d) :
    Next (SequentialFence img (fun os => fetch os.base)
      (Step img (fun os => perm os.base) (fun os => fetch os.base)
        (Resolved (request base) (resolver pick)))) (attach head c) (attach head d) := by
  unfold Next at *
  generalize shape : Result.next d = out at step
  cases step with
  | fence instruction allowed live =>
    cases shape
    exact .fence instruction allowed live
  | other ordinary step =>
    refine SequentialFence.other (c := attach head c) ordinary ?_
    cases step with
    | hardware fetched executable decoded supported hw =>
      cases shape
      exact .hardware fetched executable decoded supported hw
    | @syscall o fetched executable live valid =>
      by_cases registration : c.cpu.integer.reg Reg.a7 = syscallNumber
      · have noReturn := oldRegistration _ _ _ registration valid.2
        subst o
        contradiction
      · have admitted : Resolved (request base) (resolver pick) (attach head c).os
            c.cpu.integer (liftOutcome (attach head c).os o) := by
          exact ⟨by simp [resolver, registration, attach, valid.1],
            by simp only [request, ite_eq_right registration]; exact ⟨o, valid.2, rfl⟩⟩
        cases o <;> cases shape
        all_goals exact Step.syscall (c := attach head c) fetched executable live admitted

/-- Lift a returning prefix. Stuck, unsupported and fault transitions
cannot occur on a path between current configurations. -/
theorem lift_prefix {OS : Type} {old : Config OS → Result OS → Prop}
    {new : Config (Registered OS) → Result (Registered OS) → Prop}
    {head : Option Word}
    (lift : ∀ c d, Next old c d → Next new (attach head c) (attach head d))
    {c d : Config OS}
    (path : Core.Steps (Execution.step old) Execution.running (.current c) (.current d)) :
    Core.Steps (Execution.step new) Execution.running
      (.current (attach head c)) (.current (attach head d)) := by
  have go {x y : Execution OS}
      (steps : Core.Steps (Execution.step old) Execution.running x y) :
      ∀ c d, x = .current c → y = .current d →
        Core.Steps (Execution.step new) Execution.running
          (.current (attach head c)) (.current (attach head d)) := by
    induction steps with
    | refl =>
      intro c d hc hd
      cases hc.symm.trans hd
      exact .refl _
    | step live edge rest ih =>
      intro c d hc hd
      cases hc
      have stopped {conf : Config OS} {why : Stop} {endState : Execution OS}
          (suffix : Core.Steps (Execution.step old) Execution.running (.stopped conf why) endState) (eq : endState = .current d) :
          False := by
        cases suffix with
        | refl => cases eq
        | step dead => exact dead
      cases edge with
      | stuck => exact (stopped rest hd).elim
      | @take _ out active step =>
        cases out with
        | next n =>
          exact .step active (.take active (lift c n step)) (ih n d rfl hd)
        | unsupported => exact (stopped rest hd).elim
        | fault => exact (stopped rest hd).elim
  exact go path c d rfl rfl

#print axioms paired_registration

end NoCompiler.Deployment.Linux.RobustList
