import NoCompiler.Deployment.RV64.Liveness.DeadStack
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# A stack zone at the region's start

`RegionEqVZ` starts from two states equal but for `Z`, and lets the ends differ on `Z` and the
`N` bytes below the entry `sp` (the stack zone). When the caller's window below its `sp` is
itself dead at the region's entry (the region's own run writes it before reading it), the two
starts may already differ there: `RegionEqVZ'` starts from agreement but for `Z` and the zone.

`regionEqVZ'_of`: `RegionEqVZ` and the candidate's *window independence* (`WinIndep`: its runs
from two entry states differing only in the zone end differing only there) give `RegionEqVZ'`.
Only the candidate needs it: the original runs from the given left state itself; the candidate
first runs from the right state with the left's zone bytes, where `RegionEqVZ` applies, and
window independence carries that run over to the right state.
-/

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ)

/-- **The region equivalence with a stack zone at both ends**: as `RegionEqVZ`, from states
    equal but for `Z` and the `N` bytes below the entry `sp`. -/
def RegionEqVZ' (cL cR : Code) (D : Dom) (e : Word)
    (P : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) (V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool) (N : Nat) :
    Prop :=
  ∀ (Z : Word → Prop) (l r : NoCompiler.ISA.RV64.State), Entry D e l → P Z l →
    AgZ (fun x => Z x ∨ (NoCompiler.ISA.RV64.Spec.stackRegion l N).mem x) l r →
    Core.Exec (stepOf cL) (inDom D) (fun _ => True) l ∧
      ∀ l', Core.Run (stepOf cL) (inDom D) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom D) r r' ∧
          MAgree V (fun _ => true) (fun x => Z x ∨ (NoCompiler.ISA.RV64.Spec.stackRegion l N).mem x)
            (NoCompiler.ISA.RV64.Lowering.view l') (NoCompiler.ISA.RV64.Lowering.view r')

/-- **Window independence**: the region's runs from an entry state are matched from any state
    differing from it only in the `N` bytes below its `sp`, the ends differing only there. -/
def WinIndep (c : Code) (D : Dom) (e : Word) (N : Nat) : Prop :=
  ∀ r0 r : NoCompiler.ISA.RV64.State, r0.pc = e → AgZ (fun x => (NoCompiler.ISA.RV64.Spec.stackRegion r0 N).mem x) r0 r →
    ∀ r0', Core.Run (stepOf c) (inDom D) r0 r0' →
      ∃ r', Core.Run (stepOf c) (inDom D) r r' ∧
        AgZ (fun x => (NoCompiler.ISA.RV64.Spec.stackRegion r0 N).mem x) r0' r'

/-- `RegionEqVZ` and the candidate's window independence give `RegionEqVZ'`. -/
theorem regionEqVZ'_of {cL cR : Code} {D : Dom} {e : Word}
    {P : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop} {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} {N : Nat}
    (h : RegionEqVZ cL cR D e P V N) (hw : WinIndep cR D e N) : RegionEqVZ' cL cR D e P V N := by
  classical
  intro Z l r he hp ag
  -- the right state with the left's bytes in the zone
  let W : Word → Prop := fun x => (NoCompiler.ISA.RV64.Spec.stackRegion l N).mem x
  let r0 : NoCompiler.ISA.RV64.State := { r with mem := fun x => if W x then l.mem x else r.mem x }
  have ag0 : AgZ Z l r0 :=
    ⟨fun x hx => ag.reg x hx, fun f hf => ag.flag f hf, fun x hx => by
      show l.mem x = if W x then l.mem x else r.mem x
      split
      · rfl
      · rename_i hW
        exact ag.mem x (fun h => h.elim hx hW), ag.pc, ag.aux⟩
  obtain ⟨tot, seg⟩ := h Z l r0 he hp ag0
  refine ⟨tot, fun l' run => ?_⟩
  obtain ⟨r0', run0, ag'⟩ := seg l' run
  have hsp : r0.reg Reg.sp = l.reg Reg.sp := (ag.reg (some Reg.sp) rfl).symm
  have hreg : NoCompiler.ISA.RV64.Spec.stackRegion r0 N = NoCompiler.ISA.RV64.Spec.stackRegion l N := by
    simp only [NoCompiler.ISA.RV64.Spec.stackRegion, hsp]
  have agw : AgZ (fun x => (NoCompiler.ISA.RV64.Spec.stackRegion r0 N).mem x) r0 r :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun x hx => by
      rw [hreg] at hx
      show (if W x then l.mem x else r.mem x) = r.mem x
      exact ite_eq_right_of_eq_false _ _ (eq_false hx), rfl, rfl⟩
  have hpc : r0.pc = e := (ag.pc.symm.trans (by simp)).trans he.pc
  obtain ⟨r', runr, agr⟩ := hw r0 r hpc agw r0' run0
  refine ⟨r', runr, ?_⟩
  have m := MAgree.trans_agzW ag' agr
  rw [hreg] at m
  exact ⟨m.reg, m.flag, fun x hx => m.mem x (fun h => h.elim (fun h => hx (Or.inr h)) hx),
    m.pc, m.aux⟩

end NoCompiler.Deployment.RV64
