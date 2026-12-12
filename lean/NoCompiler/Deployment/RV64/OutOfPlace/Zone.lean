import NoCompiler.Deployment.RV64.Liveness.DeadStack
import NoCompiler.Deployment.RV64.OutOfPlace.Basic
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

open NoCompiler.Logic hiding Cert

/-!
# An out-of-place typed region with a stack zone

`regionEqVZO_typed`: `regionSegOutOfPlace` (the candidate at its own entry and domain) without
`outsAll` and `X.zone = 0`, as `regionEqVZ_typed` is `regionEqV_typed` without them in place: the
ends agree on the certificate's observed registers (`outsV X`) and on memory but for `Z` and the
`X.zone` bytes below the entry `sp`. The candidate's readable bytes lie outside `Z` (`sigPreRdVO`,
`sigPreRdV` at the candidate's entry), so a candidate with stack arguments is covered.
-/

namespace NoCompiler.Deployment.RV64.OutOfPlace.Zone
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf regionChecks regionChecks_sound regionDL regionDR
  run_regs0)
open NoCompiler.Deployment.RV64

/-- **The out-of-place region equivalence observing `V`, with a zone of `N` bytes**: as
    `RegionEqVZ`, the original at `eL` in `DL`, the candidate entered at `eR` in `DR` from the
    same state. -/
def RegionEqVZO (cL cR : Code) (DL DR : Dom) (eL eR : Word)
    (P : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) (V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool) (N : Nat) :
    Prop :=
  ∀ (Z : Word → Prop) (l r : NoCompiler.ISA.RV64.State), Entry DL eL l → Entry DR eR (l.setPc eR) →
    P Z l → NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z (l.setPc eR) r →
    Core.Exec (stepOf cL) (inDom DL) (fun _ => True) l ∧
      ∀ l', Core.Run (stepOf cL) (inDom DL) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom DR) r r' ∧
          MAgree V (fun _ => true) (fun x => Z x ∨ (NoCompiler.ISA.RV64.Spec.stackRegion l N).mem x)
            (NoCompiler.ISA.RV64.Lowering.view l') (NoCompiler.ISA.RV64.Lowering.view r')

/-- The typed precondition with the candidate's readable bytes (at its entry `eR`) outside `Z`. -/
def sigPreRdVO (fL fR : ISA.RV64.Typed.Fn) (T : Typed.TokEnv) (Z : Word → Prop) (s : NoCompiler.ISA.RV64.State) :
    Prop :=
  ∃ a : Logic.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 s ∧
    ∀ y, ((fR.sig.spec T).perm a (s.setPc fR.entry)).readable y → ¬ Z y

/-- **A typed region's checks give its out-of-place region equivalence with the certificate's
    stack zone.** -/
theorem regionEqVZO_typed {cL cR : Code} {fL fR : ISA.RV64.Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall) :
    RegionEqVZO cL cR (regionDL fL []) (regionDR fR []) fL.entry fR.entry (sigPreRdVO fL fR T)
      (outsV X) X.zone := by
  intro Z l r heL heR hpr agT
  obtain ⟨hML, hRR⟩ := regionChecks_sound hc ht T
  obtain ⟨a, hpa, hrd⟩ := hpr
  have totL : Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l :=
    Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩) (exec_top (hML a l heL hpa))
  refine ⟨totL, fun l' run => ?_⟩
  let lR := l.setPc fR.entry
  have zt : ZoneEntry X.entryZone fR.entry l lR :=
    ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨r1, hr1, hob⟩ := hRR.matchRun ⟨heL, ⟨a, hpa⟩, heR, zt⟩ totL l' run
  have hr1_0 : r1.regs 0 = l.regs 0 := by
    have h0 := run_regs0 hr1
    simpa [lR, NoCompiler.ISA.RV64.State.setPc] using h0
  have h1 : MAgree (outsV X) (fun _ => true) (fun x => (NoCompiler.ISA.RV64.Spec.stackRegion l X.zone).mem x)
      (NoCompiler.ISA.RV64.Lowering.view l') (NoCompiler.ISA.RV64.Lowering.view r1) :=
    agree_of_obsV (V := fun _ => true) (F := fun _ => true) rfl (fun _ => Iff.rfl)
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      rfl (run_regs0 run) hr1_0 hob
  have hpR := NoCompiler.ISA.RV64.Rel.Replacement.Congr.regionChecks_preR hc hpa
  have hpR' : fR.sig.Pre T a.1 a.2 lR := hpR
  have hexR := exec_iff_core_live.mp (NoCompiler.ISA.RV64.Rel.Replacement.Congr.regionChecks_meetsR hc T a lR heR hpR')
  obtain ⟨r', hr', ag'⟩ := NoCompiler.ISA.RV64.Rel.Replacement.Congr.run_congrZ (fun y hy => hrd y hy) hne hr1 hexR agT
  exact ⟨r', hr', MAgree.trans_agzW h1 ag'⟩

end NoCompiler.Deployment.RV64.OutOfPlace.Zone
