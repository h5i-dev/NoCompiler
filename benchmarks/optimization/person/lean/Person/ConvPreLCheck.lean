import Person.ConvPreLObA
import Person.ConvPreLEndOk
import Person.ConvPreLPre
import Person.ConvFinal
import Person.ConvCert
import NoCompiler.Rel.Reorder.Pre

/-! L's prelude check (entry 0x8d3e8 → oc head 0x8d69c), from its parts. -/
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem preL_check : preLB.check Lowered.isa decP Person.ConvCodes.cLc Person.ConvHotGen.Elf.Drc = true :=
  Spec.check_of_ends (n := 1) (hpre := preL_pre) (hn := preL_n) (he := fun i hi => by
    have : i = 0 := by omega
    subst this; exact preL_end0)

/-- Advance the left run from the checked entry cut to the final nest's rank-zero cut. -/
theorem preL_final_head {w0 : Nat → Word} {u sf : State} {n : Nat}
    (entry : preLB.Inv (Lowered.machU Person.RqContract.u) Lowered.isa w0 1 0 u)
    (run : Core.Run.N (ReplaceCtxRV64.stepOf Person.ConvFinal.cLc)
      (inDom Person.ConvHot.Drc) n u sf) :
    ∃ u' m N, m < n ∧ Core.Run.N (ReplaceCtxRV64.stepOf Person.ConvFinal.cLc)
      (inDom Person.ConvHot.Drc) m u' sf ∧
      Core.Steps (ReplaceCtxRV64.stepOf Person.ConvFinal.cLc) (inDom Person.ConvHot.Drc) u u' ∧
      (∀ x, ¬ preLB.WZ Lowered.isa w0 x → u'.mem x = u.mem x) ∧
      0 < N ∧ Person.ConvCert.replayCert.R.left.Inv (Lowered.machU Person.RqContract.u)
        Lowered.isa w0 N 0 u' := by
  have wx := decWxP_sound Person.LevelDec.decV_sound
  have sound : DecSound decP := decLem_sound (Person.NestDec.decS_sound wx wx)
  exact prelude_head (Lowered.symU Person.RqContract.u) sound preL_check
    (fun _ h => by change _ ∈ [] at h; simp at h) rfl rfl rfl (by native_decide)
    rfl (by native_decide) (by native_decide) w0 entry run

end Person.ConvReorder
