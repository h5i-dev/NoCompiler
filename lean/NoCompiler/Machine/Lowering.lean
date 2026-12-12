import NoCompiler.Machine.MOp.Semantics

/-! The per-ISA lowering obligation (`IsaLowering`: `lower_exact`, `lower_access`, `lower_sys`) and its consequences for the checkers. -/
namespace NoCompiler.Machine
variable {w : Nat} {R X A : Type} [DecidableEq R]

/-! ### The per-ISA obligation -/

/-- An ISA's lowering to micro-operations, with the exact correspondence (§2.2). -/
structure IsaLowering (w : Nat) where
  State : Type
  Instr : Type
  R : Type
  X : Type
  A : Type
  [decR : DecidableEq R]
  I : OpSem w R X A
  view : State → MState w R A
  unview : MState w R A → State
  /-- `unview` is a left inverse (temporaries of the lowering make `view` not onto; a run's
      final state is in the image by `lower_exact`). -/
  unview_view : ∀ s, unview (view s) = s
  /-- The ISA's own (trusted) semantics for ordinary completion. -/
  exec : Instr → State → Option State
  /-- The ISA's permission judgement for one instruction. -/
  InstrOk : Perm w → Instr → State → Prop
  /-- The ISA state passed to the environment before an external step, if reached. -/
  handoff : Instr → State → Option State
  /-- Permission required by the environment at the state passed to it. -/
  handoffOk : Perm w → State → Prop := fun _ _ => True
  lower : Instr → Option (List (MOp w R X))
  /-- (1) exact, both directions, success and failure. -/
  lower_exact : ∀ i ops s, lower i = some ops →
    (exec i s).map view = (@MOp.run w R X A decR I ops (view s)).1.toOption
  /-- (2) On completion or handoff, the ISA's permission judgement covers the observed
      micro-op trace and any permissions required at the handoff. -/
  lower_access : ∀ i ops s P, lower i = some ops →
    (@MOp.run w R X A decR I ops (view s)).1 ≠ .fault →
    (InstrOk P i s ↔ (∀ e ∈ (@MOp.run w R X A decR I ops (view s)).2, e.allowedBy P) ∧
      ∀ t, handoff i s = some t → handoffOk P t)
  /-- (3) exact correspondence of the state handed to the environment. The run follows
      the chosen branches of nested conditionals and stops at the first trap or fault. -/
  lower_sys : ∀ i ops s, lower i = some ops →
    (handoff i s).map view = (@MOp.run w R X A decR I ops (view s)).1.handoff

namespace IsaLowering
variable (L : IsaLowering w)

/-- The lowered run of `i` at `s`. -/
def runAt (_i : L.Instr) (ops : List (MOp w L.R L.X)) (s : L.State) :
    Out w L.R L.A × List (Ev w) :=
  @MOp.run w L.R L.X L.A L.decR L.I ops (L.view s)

/-- Check a transfer only when the instruction has a lowering. -/
def checkTransfer (i : L.Instr) (check : List (MOp w L.R L.X) → Bool) : Bool :=
  (L.lower i).any check

theorem checkTransfer_sound {i : L.Instr} {check : List (MOp w L.R L.X) → Bool}
    (h : L.checkTransfer i check = true) :
    ∃ ops, L.lower i = some ops ∧ check ops = true := by
  cases hl : L.lower i with
  | none => simp [checkTransfer, hl] at h
  | some ops => exact ⟨ops, rfl, by simpa [checkTransfer, hl] using h⟩

/-- The lowered run succeeds with `m`: the ISA step exists and is `unview m`. -/
theorem exec_of_run_ok {i : L.Instr} {ops} {s : L.State} {m : MState w L.R L.A}
    (hl : L.lower i = some ops) (hr : (L.runAt i ops s).1 = .ok m) :
    L.exec i s = some (L.unview m) := by
  have h := L.lower_exact i ops s hl
  unfold runAt at hr
  rw [hr] at h
  simp only [Out.toOption] at h
  cases he : L.exec i s with
  | none => rw [he] at h; cases h
  | some s' =>
    rw [he] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h, L.unview_view]

/-- The ISA step is `none` exactly when the lowered run faults or stops at `sys`. -/
theorem exec_none_iff {i : L.Instr} {ops} {s : L.State} (hl : L.lower i = some ops) :
    L.exec i s = none ↔ (L.runAt i ops s).1.toOption = none := by
  have h := L.lower_exact i ops s hl
  unfold runAt
  rw [← h]
  cases L.exec i s <;> simp

/-- The ISA step result, viewed, is the run's. -/
theorem exec_view {i : L.Instr} {ops} {s s' : L.State} (hl : L.lower i = some ops)
    (he : L.exec i s = some s') : (L.runAt i ops s).1.toOption = some (L.view s') := by
  have h := L.lower_exact i ops s hl
  unfold runAt
  rw [← h, he]; rfl

/-- An ordinary ISA successor is exactly the completion of its lowered run. -/
theorem run_ok_of_exec {i : L.Instr} {ops} {s t : L.State} (hl : L.lower i = some ops)
    (he : L.exec i s = some t) : (L.runAt i ops s).1 = .ok (L.view t) := by
  have hv := L.exec_view hl he
  cases ho : (L.runAt i ops s).1 <;> simp_all [Out.toOption]

/-- A state given to the environment is exactly the trap result of its lowered run. -/
theorem run_trap_of_handoff {i : L.Instr} {ops} {s t : L.State} (hl : L.lower i = some ops)
    (he : L.handoff i s = some t) : (L.runAt i ops s).1 = .trap (L.view t) := by
  have hv := L.lower_sys i ops s hl
  change (L.handoff i s).map L.view = (L.runAt i ops s).1.handoff at hv
  rw [he] at hv
  cases ho : (L.runAt i ops s).1 <;> simp_all [Out.handoff]

/-- A trap hands the corresponding ISA state to the environment. -/
theorem handoff_of_run_trap {i : L.Instr} {ops} {s : L.State} {m : MState w L.R L.A}
    (hl : L.lower i = some ops) (hr : (L.runAt i ops s).1 = .trap m) :
    L.handoff i s = some (L.unview m) := by
  have h := L.lower_sys i ops s hl
  unfold runAt at hr
  rw [hr] at h
  cases hh : L.handoff i s with
  | none => simp [hh, Out.handoff] at h
  | some s' =>
    simp only [hh, Option.map_some, Out.handoff, Option.some.injEq] at h
    rw [← h, L.unview_view]

/-- Ordinary completion has no environment permission obligation. -/
theorem lower_access_ok {i : L.Instr} {ops} {s : L.State} {m : MState w L.R L.A}
    (P : Perm w) (hl : L.lower i = some ops) (hr : (L.runAt i ops s).1 = .ok m) :
    L.InstrOk P i s ↔ ∀ e ∈ (L.runAt i ops s).2, e.allowedBy P := by
  have hnone : L.handoff i s = none := by
    have hs := L.lower_sys i ops s hl
    unfold runAt at hr
    rw [hr] at hs
    cases ho : L.handoff i s <;> simp [ho, Out.handoff] at hs ⊢
  have hnf : (L.runAt i ops s).1 ≠ .fault := by simp [hr]
  rw [L.lower_access i ops s P hl hnf, hnone]
  simp [runAt]

/-- An ordinary lowered step remains permitted under a larger permission. -/
theorem instrOk_mono_of_exec {i : L.Instr} {ops} {s t : L.State} {P Q : Perm w}
    (hl : L.lower i = some ops) (he : L.exec i s = some t) (hPQ : P.le Q)
    (hp : L.InstrOk P i s) : L.InstrOk Q i s := by
  have hr := L.run_ok_of_exec hl he
  exact (L.lower_access_ok Q hl hr).mpr fun e hex =>
    Ev.allowedBy_mono hPQ ((L.lower_access_ok P hl hr).mp hp e hex)

/-- A trap requires permissions for the trace and for the state given to the environment. -/
theorem lower_access_trap {i : L.Instr} {ops} {s : L.State} {m : MState w L.R L.A}
    (P : Perm w) (hl : L.lower i = some ops) (hr : (L.runAt i ops s).1 = .trap m) :
    L.InstrOk P i s ↔ (∀ e ∈ (L.runAt i ops s).2, e.allowedBy P) ∧
      L.handoffOk P (L.unview m) := by
  have hnf : (L.runAt i ops s).1 ≠ .fault := by simp [hr]
  rw [L.lower_access i ops s P hl hnf, L.handoff_of_run_trap hl hr]
  simp [runAt]

/-- A fault has neither an ordinary successor nor an environment handoff. -/
theorem run_fault_iff {i : L.Instr} {ops} {s : L.State} (hl : L.lower i = some ops) :
    (L.runAt i ops s).1 = .fault ↔ L.exec i s = none ∧ L.handoff i s = none := by
  have hex := L.exec_none_iff (s := s) hl
  have hsys := L.lower_sys i ops s hl
  change (L.handoff i s).map L.view = (L.runAt i ops s).1.handoff at hsys
  have hn : L.handoff i s = none ↔ (L.runAt i ops s).1.handoff = none := by
    rw [← hsys]
    cases L.handoff i s <;> simp
  rw [hex, hn]
  cases (L.runAt i ops s).1 <;> simp [Out.toOption, Out.handoff]

/-- Safety of one step, as the checkers prove it: every access of the lowered run allowed and
    the run not faulting. -/
theorem safe_iff {i : L.Instr} {ops} {s : L.State} (P : Perm w) (hl : L.lower i = some ops) :
    (L.InstrOk P i s ∧ L.exec i s ≠ none) ↔
      ((∀ e ∈ (L.runAt i ops s).2, e.allowedBy P) ∧ (L.runAt i ops s).1.toOption ≠ none) := by
  rw [Ne, L.exec_none_iff hl]
  cases hr : (L.runAt i ops s).1 with
  | ok m => simp [hr, Out.toOption, L.lower_access_ok P hl hr]
  | fault | trap => simp [hr, Out.toOption]

end IsaLowering

end NoCompiler.Machine