import PersonScan.OneShotElf
import Person.ConvE2E
import Person.ConvFast

/-! # `hfast` for the one-shot patch, top down (skeleton)

`FastEquiv` (the conv fast path, `conv_rq_final`'s `hfast`) from the existing chain:
`fastEquiv_of_regionEqVZ` ← `RegionEqVZ` ← `regionEq_sums` (the side summaries, the
comparison `ConvCmp`, the epilogue), the candidate's termination coming from its typing
(`hexR_of_meets` inside `regionEq_sums`). Every `sorry` below is one open obligation. -/

namespace PersonScan.HFast
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open PersonScan.OneShotElf
open Person.ConvHot (elfP Dc Drc ec Prc FastEquiv)
open Person.Orig (imgL)
open Person.ConvHotGen.HotScansQ (K S)
open Person.ConvCodes (cLc cRc)
open Person.ConvE2E

theorem hfast_final (E : SysEnv) {inp : Linux.Input} {chP : LinuxRV64.Choice}
    (fp : NoCompiler.Reg → Word) (Pt : (Word → Prop) → NoCompiler.State → Prop) :
    FastEquiv E imgL Person.ConvHot.imgR fullDom (initM elfP inp chP fp) Zall K S (Prc Pt) := by
  -- the region statement (both codes on `Drc` from `ec`, guard true)
  have region : RegionEqVZ cLc cRc Drc ec
      (fun Z s => Prc Pt Z s ∧ Person.ConvGuard.Guard s) Person.ConvHotExit.Vret 2400 := by
    refine regionEq_sums (V := Person.ConvHotExit.Vret) (N := 2400) ?hmL ?hmR ?hpreL ?hpreR
      ?sumL ?sumR ?cmp hwL_bci hwR_bci ?hdec ?hpR ?hs ?hepi
    case hmL => sorry      -- typing of the original body (tool: typed checker)
    case hmR => sorry      -- typing of the candidate body (gives its termination)
    case hpreL => sorry    -- entry state meets the original's signature
    case hpreR => sorry    -- entry state meets the candidate's signature
    case sumL => sorry     -- original loop summary: sum_of_side (check, visitOk, values)
    case sumR => sorry     -- candidate loop summary
    case cmp => sorry      -- closed forms agree: ConvCmp.cmp_lanes via cmp_plug
    case hdec => sorry     -- the decision procedure is sound
    case hpR => sorry      -- candidate prelude precondition
    case hs => sorry       -- both preludes reach the loop heads (entry → Start)
    case hepi => sorry     -- epilogues: hepi_of epi_check (hra_of …)
  -- the scans' exit facts for the one-shot dead and stack maps
  have hexit : ExitHyp E imgL fullDom (initM elfP inp chP fp) Drc K Person.ConvHotExit.Vret := by
    sorry
  have hexs : ExitStackHyp E imgL fullDom (initM elfP inp chP fp) Drc ec 2400 S := by
    sorry
  exact Person.ConvFast.fastEquiv_of_regionEqVZ region Person.ConvCodes.bindL
    Person.ConvCodes.bindR (fun _ _ => fullDom_mem _)
    (fun s _ h => Person.ConvHotExit.hret_of s h) (by decide) (by native_decide)
    (by native_decide) hexit hexs

end PersonScan.HFast
