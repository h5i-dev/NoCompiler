import Person.Program.Replacement.HotFalse
import Person.Program.Replacement.HotImage
import NoCompiler.Deployment.RV64.Liveness.DeadStackScan
import NoCompiler.Deployment.RV64.Liveness.DeadScanO
import NoCompiler.Deployment.RV64.Liveness.DeadRegionW
import NoCompiler.Deployment.RV64.Linux.SysE
import NoCompiler.Deployment.RV64.RegionMono

/-! # conv + requant in one step

`conv_hot_imageW`: the original image (`imgL`) to the image with both changes (`imgR`, requant in
place and ConvPerChannel hot-patched), by `refine_inPlace_hotPatch_condW`: one simulation for
both regions, so no intermediate image and no obligation about it. The conclusion is `CondTotalRefine` (the original's normal termination is
preserved), so the original's own safety and termination are not hypotheses.

The tool's maps scan requant as ordinary code (`Dc`, not `Dc ++ Dq`). When the stack map has a
window at requant's entry (conv's frame, which differs between the images), the window condition
`hwq` needs `winHyp_of_scan`; with `HotScansQ` it has none (`WinOkQ.inl`).
-/

namespace Person.ConvHot
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64
open NoCompiler.Rel.Replacement.Safe (FaultFreeS TermS)
open Person.RqFastL4 (fnL obsV)

/-- The changed code: the patch's bytes and requant. -/
abbrev Dch : Dom := Dc ++ Dq

theorem dc_dq_disj (pc : Word) (h : Dc.mem pc) : ¬ Dq.mem pc := by
  rw [show Dq = [(0x8dbf4, 140)] from Person.L4Fast.region_eq]
  simp only [Dc, Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq] at h ⊢
  bv_omega

theorem entry_dq : Dq.mem fnL.entry := by
  rw [show Dq = [(0x8dbf4, 140)] from Person.L4Fast.region_eq,
    show fnL.entry = 0x8dbf4 by decide +kernel]
  decide

theorem fetch_out (pc : Word) (h : ¬ Dch.mem pc) : imgL.fetch pc = imgR.fetch pc := by
  rw [NoCompiler.Deployment.RV64.OutOfPlace.dom_mem_append, not_or] at h
  exact hfetch pc h.1 h.2

theorem conv_hot_imageW (E : SysEnv) (s0 r0 : NoCompiler.ISA.RV64.Mixed.State) (Z : Word → Prop) (K : DeadMap)
    (S : StackMap) (T : Typed.TokEnv) (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop)
    (Xd Xr Xj : List Word) (foot : NoCompiler.ISA.RV64.State → Word → Prop)
    (regs : NoCompiler.ISA.RV64.State → List NoCompiler.Reg)
    -- requant's observed registers: at most the region proof's (`obsV`)
    (Vq : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool) (hVq : ∀ r, Vq r = true → obsV r = true)
    -- checked by the tool: the scans (the dead map's entries inside requant skipped: they are the
    -- candidate's)
    (hdead : deadOkXO imgL.fetch Dc Dq K Xd = true)
    (hstack : stackOk imgL.fetch Dc K S Xr Xj = true)
    (hinq : InCongrE E imgR Dq fnL.entry K Vq)
    (hno : ∀ pc, Dch.mem pc → noEcall imgL.fetch pc = true)
    (hK0 : K.lookup ec = none) (hS0 : S.lookup ec = none)
    (hK1 : ∀ x : NoCompiler.Reg, x ≠ 0 → vAt K 0x8d3ec#64 (some x) = true →
      x ∈ Person.ConvGuard.certAlI.outs)
    (hS1 : ∀ (s : NoCompiler.ISA.RV64.State) (x : Word), (NoCompiler.ISA.RV64.Spec.stackRegion s 104).mem x →
      inWin (wAt S 0x8d3ec#64) ((Person.ConvGuard.stepA s).reg Reg.sp) x)
    -- named: the hot region
    (hfast : FastEquiv E imgL imgR fullDom s0 Z K S (Prc Pt))
    (hZ : ∀ y : Word, Z y → y.toNat < 0x10f000)
    (hspPt : ∀ s, Pt Z s → Person.ConvGuard.SpHigh s)
    (hnore : ∀ lk : NoCompiler.ISA.RV64.Mixed.State, lk.integer.pc = 0x8d3ec#64 → ReachedM E imgL fullDom s0 lk →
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
    hmiss l hr hl (by simp [Machine.Dom.mem])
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
