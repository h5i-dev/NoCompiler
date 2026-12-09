import NoCompiler.Rel.Replacement.Mixed.DeadScanO
import Person.ConvHotMain
import NoCompiler.Rel.Replacement.Mixed.DeadRegionW
import NoCompiler.Rel.Replacement.Mixed.SysE
import NoCompiler.Rel.Replacement.Mixed.RegionMono

/-! # conv + requant in one step

`conv_hot_imageW`: the original image (`imgL`) to the image with both changes (`imgR`, requant in
place and ConvPerChannel hot-patched), by `refine_inPlace_hotPatch_condW`: one simulation for
both regions, so no intermediate image and no obligation about it (unlike the sequential route
`ConvHotTrans`). The conclusion is `CondTotalRefine` (the original's normal termination is
preserved), so the original's own safety and termination are not hypotheses.

The tool's maps scan requant as ordinary code (`Dc`, not `Dc ++ Dq`). When the stack map has a
window at requant's entry (conv's frame, which differs between the images), the window condition
`hwq` needs `winHyp_of_scan`; with `HotScansQ` it has none (`WinOkQ.inl`).
-/

namespace Person.ConvHot
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceMixed
open Person.RqFastL4 (fnL obsV)

theorem conv_hot_imageW (E : SysEnv) (s0 r0 : RV64Mixed.State) (Z : Word → Prop) (K : DeadMap)
    (S : StackMap) (T : Typed.TokEnv) (Pt : (Word → Prop) → NoCompiler.State → Prop)
    (Xd Xr Xj : List Word) (foot : NoCompiler.State → Word → Prop)
    (regs : NoCompiler.State → List NoCompiler.Reg)
    -- requant's observed registers: at most the region proof's (`obsV`)
    (Vq : RV64MixedLower.Reg → Bool) (hVq : ∀ r, Vq r = true → obsV r = true)
    -- checked by the tool: the scans (the dead map's entries inside requant skipped: they are the
    -- candidate's)
    (hdead : deadOkXO imgL.fetch Dc Dq K Xd = true)
    (hstack : stackOk imgL.fetch Dc K S Xr Xj = true)
    (hinq : InCongrE E imgR Dq fnL.entry K Vq)
    (hno : ∀ pc, Dch.mem pc → noEcall imgL.fetch pc = true)
    (hK0 : K.lookup ec = none) (hS0 : S.lookup ec = none)
    (hK1 : ∀ x : NoCompiler.Reg, x ≠ 0 → vAt K 0x8d3ec#64 (some x) = true →
      x ∈ Person.ConvGuard.certAlI.outs)
    (hS1 : ∀ (s : NoCompiler.State) (x : Word), (Spec.stackRegion s 104).mem x →
      inWin (wAt S 0x8d3ec#64) ((Person.ConvGuard.stepA s).reg Reg.sp) x)
    -- named: the hot region
    (hfast : FastEquiv E imgL imgR fullDom s0 Z K S (Prc Pt))
    (hZ : ∀ y : Word, Z y → y.toNat < 0x10f000)
    (hspPt : ∀ s, Pt Z s → Person.ConvGuard.SpHigh s)
    (hnore : ∀ lk : RV64Mixed.State, lk.integer.pc = 0x8d3ec#64 → ReachedM E imgL fullDom s0 lk →
      ∀ u, ReachedM E imgL Drc lk u → inP Drc u → ¬ Dc.mem u.integer.pc)
    -- requant's entry window
    (hwq : WinOkQ E imgL fullDom s0 S Dq fnL.entry (sigPreRdV fnL Person.RqFastL4.fnR T))
    -- the original program's
    (ag0 : AgM Z s0 r0)
    (hcfiq : CfiHyp E imgL fullDom s0 Dq fnL.entry) (hcfic : CfiHyp E imgL fullDom s0 Dc ec)
    (hentryq : EntryHypE E imgL fullDom s0 Dq fnL.entry (sigPreRdV fnL Person.RqFastL4.fnR T) Z)
    (hentryc : EntryHypE E imgL fullDom s0 Dc ec (Prc Pt) Z)
    (hmiss : MissHypM E imgL fullDom s0 [] Z)
    (hjump : DeadJumpHyp E imgL fullDom s0 K Xd)
    (hrd : DeadStackReadHyp E imgL fullDom s0 S Xr) (hjs : DeadStackJumpHyp E imgL fullDom s0 S Xj)
    (hexitq : ExitHyp E imgL fullDom s0 Dq K Vq)
    (hloc : EnvRegs E foot regs) (hsm : SysMissHyp E imgL fullDom s0 foot Z)
    (hsd : SysDeadHyp E imgL fullDom s0 regs K) (hss : SysStackHyp E imgL fullDom s0 foot S) :
    ∃ gs : List (SegW E imgL imgR fullDom s0 Z K S),
      Core.CondTotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
        (InvMW E imgL fullDom s0 Z K S gs) s0 r0 := by
  have hmissD : ∀ D : Dom, MissHypM E imgL fullDom s0 D Z := fun _ l hr hl _ =>
    hmiss l hr hl (by simp [Shared.Dom.mem])
  have hecall : ∀ pc, imgL.fetch pc = some (.ordinary, 0x00000073) →
      imgL.fetch pc = imgR.fetch pc := fun pc hf =>
    fetch_out pc fun hD => by have := hno pc hD; simp [noEcall, hf] at this
  exact refine_inPlace_hotPatch_condW ((Person.RqFastL4.region_equiv T).mono hVq) bindRqL bindRqR hinq
    entry_dq hwq hexitq GuardM dc_drc dq_drc dc_dq_disj (fun _ _ => fullDom_mem _) hfast
    (guardFalseM_of E imgL imgR s0 Z K S Pt hZ hspPt bindI bindA bindJump hK0 hS0 hK1 hS1 hnore
      hfetch)
    (fun pc h1 h2 => hfetch pc h1 h2) ag0 hcfiq hcfic hentryq hentryc (hmissD _)
    (deadWStepHypO_of_scan hdead hjump hstack (hmissD _) hrd hjs)
    (sysHypWO_of_regsE hloc hsm hsd hss hdead hecall)

end Person.ConvHot
