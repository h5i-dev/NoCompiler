import NoCompiler.Deployment.Linux.Observable
open NoCompiler.ISA.RV64

/-! Relate the projections of two kernel replies, independently of the
syscall provider and the particular ELF images. -/
namespace NoCompiler.Deployment.Linux
open NoCompiler.Rel
open NoCompiler NoCompiler.Deployment.RV64

inductive CoupledOutcome {OS : Type} (Z : Word → Prop) (osRel : OS → OS → Prop) :
    Outcome OS → Outcome OS → Prop
  | returned {l r e events} (os : osRel l r)
      (copies : ∀ c ∈ e.copies, ∀ x, ¬ Z x →
        (c.1.base.toNat ≤ x.toNat ∧ x.toNat < c.1.base.toNat + c.1.size) →
        ¬ Z (c.2 + (x - c.1.base))) :
      CoupledOutcome Z osRel (.returned l e events) (.returned r e events)
  | exited {l r status events} (os : osRel l r) :
      CoupledOutcome Z osRel (.exited l status events) (.exited r status events)
  | unsupported (number : Word) : CoupledOutcome Z osRel (.unsupported number) (.unsupported number)
  | fault : CoupledOutcome Z osRel .fault .fault

private theorem returned_agm {Z : Word → Prop} {l r : NoCompiler.ISA.RV64.Mixed.State}
    (related : AgM Z l r) (e : Effects) (events : List Event)
    (copy : ∀ c ∈ e.copies, ∀ x, ¬ Z x →
      (c.1.base.toNat ≤ x.toNat ∧ x.toNat < c.1.base.toNat + c.1.size) →
      ¬ Z (c.2 + (x - c.1.base))) :
    AgM Z {l with integer := returnState l.integer e events}
      {r with integer := returnState r.integer e events} := by
  obtain ⟨cpu, ext⟩ := agm_iff.mp related
  obtain ⟨regs, pc, trace, exit, mem⟩ := agz_iff.mp cpu
  apply agm_iff.mpr
  refine ⟨agz_iff.mpr ⟨?_, ?_, ?_, ?_, e.apply_congr mem copy⟩, ext⟩
  · change (l.integer.sysRet e.result).regs = (r.integer.sysRet e.result).regs
    simp only [State.sysRet, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.setPc, show Reg.a0 ≠ 0 by decide, if_false, regs]
  · change l.integer.pc + 4 = r.integer.pc + 4
    rw [pc]
  · change l.integer.trace ++ events = r.integer.trace ++ events
    rw [trace]
  · exact exit

private theorem exited_agm {Z : Word → Prop} {l r : NoCompiler.ISA.RV64.Mixed.State}
    (related : AgM Z l r) (status : Word) (events : List Event) :
    AgM Z {l with integer :=
        {l.integer.halt status with trace := l.integer.trace ++ events ++ [.exit status]}}
      {r with integer :=
        {r.integer.halt status with trace := r.integer.trace ++ events ++ [.exit status]}} := by
  obtain ⟨cpu, ext⟩ := agm_iff.mp related
  obtain ⟨regs, pc, trace, _, mem⟩ := agz_iff.mp cpu
  apply agm_iff.mpr
  refine ⟨agz_iff.mpr ⟨regs, pc, ?_, rfl, mem⟩, ext⟩
  change l.integer.trace ++ events ++ [.exit status] = r.integer.trace ++ events ++ [.exit status]
  rw [trace]

/-- Common replies preserve state agreement and stop classification.
Unsupported and fault replies are projected as explicit terminal states. -/
theorem CoupledOutcome.project {OS : Type} {Z : Word → Prop} {osRel : OS → OS → Prop}
    {l r : Config OS} {left right : Outcome OS}
    (cpu : AgM Z l.cpu r.cpu) (os : osRel l.os r.os)
    (reply : CoupledOutcome Z osRel left right) :
    let x := Execution.follow l (applyOutcome l left)
    let y := Execution.follow r (applyOutcome r right)
    AgM Z x.config.cpu y.config.cpu ∧ osRel x.config.os y.config.os ∧
      x.stop = y.stop ∧ (x.running ↔ y.running) := by
  cases reply with
  | @returned _ _ effects events next copy =>
    have agree := returned_agm cpu effects events copy
    have exit := agm_exit agree
    exact ⟨agree, next, congrArg (Option.map Stop.exit) exit, by
      change _ = none ↔ _ = none
      rw [exit]⟩
  | exited next =>
    exact ⟨exited_agm cpu _ _, next, rfl, Iff.rfl⟩
  | unsupported => exact ⟨cpu, os, rfl, Iff.rfl⟩
  | fault => exact ⟨cpu, os, rfl, Iff.rfl⟩

end NoCompiler.Deployment.Linux
