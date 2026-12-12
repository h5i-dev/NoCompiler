import NoCompiler.ISA.RV64.Rel.Composition.CallProof
import NoCompiler.ISA.AArch64.Rel.Link
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Equal decoding at a shared address gives the same permission-checked step in both images. -/

namespace NoCompiler.Deployment.Link

theorem step_iff_of_same_decode {L R : Code} {P : Perm} {s t : State}
    (same : L.instr s.pc = R.instr s.pc) : Step L P s t ↔ Step R P s t := by
  have go (a b : Code) (eq : a.instr s.pc = b.instr s.pc) (h : Step a P s t) : Step b P s t := by
    cases h with
    | exec live hi allowed hx => exact .exec live (eq ▸ hi) allowed hx
    | sys live hi allowed hx => exact .sys live (eq ▸ hi) allowed hx
  exact ⟨go L R same, go R L same.symm⟩

/-- Translate RV64's native reachability judgment to the common composition logic. -/
theorem reach_iff_core {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State} :
    Reach c P D Q s ↔ Core.Reach (Step c P) (fun t => D.mem t.pc) Q s := by
  constructor
  · intro h
    induction h with
    | done hq => exact .done hq
    | step hd hex _ ih => exact .step hd hex ih
  · intro h
    induction h with
    | done hq => exact .done hq
    | step hd hex _ ih => exact .step hd hex ih

/-- Run a callee checked under a smaller executable domain and resume the caller.
    The postcondition can carry saved registers, stack permissions and the link address. -/
theorem reach_of_call {c : Code} {P PC : Perm} {caller callee : Dom}
    {entry returned post : State → Prop} {s : State}
    (transfer : Reach c P caller entry s)
    (inside : callee.sub caller) (permissions : PC.le P)
    (body : ∀ u, entry u → Exec c PC callee returned u)
    (resume : ∀ u, Final callee u → returned u → Reach c P caller post u) :
    Reach c P caller post s :=
  reach_iff_core_live.mpr <|
    rv64Target.call (reach_iff_core_live.mp transfer) inside permissions
      (fun u hu => exec_iff_core_live.mp (body u hu))
      (fun u hout hret => reach_iff_core_live.mp (resume u (not_inD_iff_final.mp hout) hret))

/-- A shared derivation establishes the same exit postcondition for both RV64 images. -/
theorem exec_of_common_reach {L R : Code} {P : Perm} {DL DR : Dom}
    {Q : State → Prop} {s : State}
    (h : Core.CommonReach (Step L P) (Step R P)
      (fun t => DL.mem t.pc) (fun t => DR.mem t.pc) Q s)
    (exit : ∀ t, Q t → Final DL t ∧ Final DR t) : Exec L P DL Q s ∧ Exec R P DR Q s :=
  ⟨(reach_iff_core.mpr h.sound.1).mono (fun t hq => ⟨(exit t hq).1, hq⟩),
   (reach_iff_core.mpr h.sound.2).mono (fun t hq => ⟨(exit t hq).2, hq⟩)⟩

end NoCompiler.Deployment.Link
