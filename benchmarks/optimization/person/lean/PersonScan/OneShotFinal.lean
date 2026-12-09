import PersonScan.OneShotDead
import PersonScan.OneShotScans
import PersonScan.OneShotNo
import PersonScan.OneShotS1
import PersonScan.OneShotTargets
import PersonScan.OneShotReads

/-!
# conv + requant from the files, with the patch's scans discharged

`conv_rq_elf` with its tool-checked scan hypotheses closed by kernel checks of the original image
(`hdead`, `hstack`, `hno`, `hK0`, `hS0`, `hK1`), the stack-window fact `hS1` by hand, and conv's
entry predicate strengthened by `SpHigh` (`PtS`), which closes `hspPt`: the stack's being above
the new segment at conv's entry is part of conv's entry contract (`hentryc`). The empty stack-read
exception list gives `hrd`, and the absence of `ecall` at the maps' keys gives `hsd` and `hss`.
The original-image scans and `EnvRegs` handle syscall returns to the two patched regions.
Conv's static entries use the exception scan. The indirect transfers into the protected
addresses without a checked predecessor pair require `OriginHyp`. The original requant
instructions have no data reads at reached PCs.
-/
namespace PersonScan.OneShotFinal
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open PersonScan.OneShotElf
open Person.ConvHot (elfO elfP elfR)
open Person.Orig (imgL)
open Person.ConvHot (Dc Dq Dch Drc ec Prc FastEquiv)
open Person.ConvHotGen.HotScansQ (K S Xd Xj)
open Person.RqFastL4 (fnL)

/-- conv's entry predicate, with the stack above the new segment. -/
def PtS (Pt : (Word → Prop) → NoCompiler.State → Prop) : (Word → Prop) → NoCompiler.State → Prop :=
  fun Z s => Pt Z s ∧ Person.ConvGuard.SpHigh s

theorem conv_rq_final (E : SysEnv) {inp inr : Linux.Input} {chP chR : LinuxRV64.Choice}
    (h : Linux.Coupled inp inr chP chR) (aux : chP.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (Pt : (Word → Prop) → NoCompiler.State → Prop)
    (foot : NoCompiler.State → Word → Prop) (regs : NoCompiler.State → List NoCompiler.Reg)
    (hfast : FastEquiv E imgL Person.ConvHot.imgR fullDom (initM elfP inp chP fp) Zall K S
      (Prc (PtS Pt)))
    (horigin : PersonScan.OneShotTargets.OriginHyp E inp chP fp)
    (hcallsp : CallSpHyp E imgL fullDom (initM elfP inp chP fp) PersonScan.Hyps.callSites)
    (hpre : PreHyp E imgL fullDom (initM elfP inp chP fp) fnL T)
    (hentryc : EntryHypE E imgL fullDom (initM elfP inp chP fp) Dc ec (Prc (PtS Pt)) Zall)
    (hmiss : MissHypM E imgL fullDom (initM elfP inp chP fp) (regionDL fnL []) Zall)
    (hjump : DeadJumpHyp E imgL fullDom (initM elfP inp chP fp) K Xd)
    (hjs : DeadStackJumpHyp E imgL fullDom (initM elfP inp chP fp) S Xj)
    (hloc : EnvRegs E foot regs)
    (hsm : SysMissHyp E imgL fullDom (initM elfP inp chP fp) foot Zall)
    (hphdr : PhdrHypC E (initM elfO inp chP fp) (initM elfP inp chP fp)) :
    ∃ gs : List (SegW E imgL Person.ConvHot.imgR fullDom (initM elfP inp chP fp) Zall K S),
      Core.CondTotalRefine (stepM E imgL) (stepM E Person.ConvHot.imgR) (inP fullDom)
        (inP fullDom)
        (fun o r => ∃ l, AgM Zp o l ∧
          InvMW E imgL fullDom (initM elfP inp chP fp) Zall K S gs l r)
        (initM elfO inp chP fp) (initM elfR inr chR fp) := by
  obtain ⟨hdynJ, hcallJ⟩ := PersonScan.OneShotTargets.rq horigin
  have hdyn := dynHyp_of_jump hloc PersonScan.OneShotResume.rq hdynJ
  have hcall := callHyp_of_jump hloc PersonScan.OneShotResume.rq
    (by rw [PersonScan.Cfi.regD, PersonScan.Cfi.entryL]; decide) hcallJ
  have hallReads := PersonScan.OneShotReads.miss rfl hdyn hcall hcallsp hmiss
  obtain ⟨hjumpc, hcallc⟩ := PersonScan.OneShotTargets.conv horigin
  have hxc := PersonScan.OneShotTargets.avoids horigin hloc
  exact conv_rq_elf E h aux fp T (PtS Pt) foot regs PersonScan.OneShotDead.hdead
    PersonScan.OneShotScans.hstack PersonScan.OneShotNo.hno PersonScan.OneShotScans.hK0
    PersonScan.OneShotScans.hS0 PersonScan.OneShotScans.hK1 PersonScan.OneShotS1.hS1 hfast
    (fun _ hs => hs.2) hdyn hcall hcallsp hpre (PersonScan.OneShotConvCfi.cfi hloc hjumpc hxc)
    (callHyp_of_jump hloc PersonScan.OneShotResume.conv (by decide) hcallc)
    hentryc hallReads hjump deadStackReadHyp_nil
    hjs hloc hsm PersonScan.OneShotDead.hsd PersonScan.OneShotScans.hss hphdr

end PersonScan.OneShotFinal

#print axioms PersonScan.OneShotFinal.conv_rq_final
