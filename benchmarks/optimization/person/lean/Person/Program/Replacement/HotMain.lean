import Person.Program.Replacement.HotFalse
import Person.Program.Replacement.HotImage
import NoCompiler.Rel.Replacement.Mixed.Liveness.DeadStackScan

/-! # ConvHot for the patched person image

`conv_hot_image`: `conv_hot` for the original's text (`imgL`) and the patched image (`imgR`,
`Person.ConvHot.ConvHotImg`): requant in place, ConvPerChannel hot-patched into the new segment.
The images' facts (the codes bound, the entry jump, the same fetch outside the patch and requant)
are proved (`Person/ConvHotImg.lean`); the guard false is `guardFalseM_of`.

The hypotheses, by kind:
- **checked by the tool** (scans of the images, booleans): the dead map with exceptions
  (`deadOkX`) and the stack map (`stackOk`) outside the changed code `Dc ++ Dq`, the candidate
  requant's words against the dead map (`regionInOk`), no `ecall` in the changed code, and the
  two maps at the patch's entry and resume pcs (`hK0`, `hS0`, `hK1`, `hS1`);
- **named** (the region's behaviour): `FastEquiv` (P/V's `fast_equiv`), `hnore` (the body does not re-enter the patch);
- **the original program's** (as in `Person.Requant.InPlace`): fault-freedom, termination, H-cfi, H-entry
  (with `Hyp` in the hot region's precondition), H-miss, H-exit, the H-deadjump and H-deadstack
  obligations, H-sys from register locality.
-/

namespace Person.ConvHot
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceMixed
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open Person.RqFastL4 (fnL obsV)

/-- The changed code: the patch's bytes and requant. -/
abbrev Dch : Dom := Dc ++ Dq

theorem dc_dq_disj (pc : Word) (h : Dc.mem pc) : ¬ Dq.mem pc := by
  rw [show Dq = [(0x8dbf4, 140)] from Person.L4Fast.region_eq]
  simp only [Dc, Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq] at h ⊢
  bv_omega

theorem entry_dq : Dq.mem fnL.entry := by
  rw [show Dq = [(0x8dbf4, 140)] from Person.L4Fast.region_eq,
    show fnL.entry = 0x8dbf4 by decide +kernel]
  decide

theorem fetch_out (pc : Word) (h : ¬ Dch.mem pc) : imgL.fetch pc = imgR.fetch pc := by
  rw [NoCompiler.Rel.ReplaceMixedOutOfPlace.dom_mem_append, not_or] at h
  exact hfetch pc h.1 h.2

/-- **ConvHot, the patched person image.** -/
theorem conv_hot_image (E : SysEnv) (s0 r0 : RV64Mixed.State) (Z : Word → Prop) (K : DeadMap)
    (S : StackMap) (T : Typed.TokEnv) (Pt : (Word → Prop) → NoCompiler.State → Prop)
    (Xd Xr Xj : List Word) (foot : NoCompiler.State → Word → Prop)
    (regs : NoCompiler.State → List NoCompiler.Reg)
    -- checked by the tool: the scans
    (hdead : deadOkX imgL.fetch Dch K Xd = true)
    (hstack : stackOk imgL.fetch Dch K S Xr Xj = true)
    (hinq : regionInOk imgR.fetch Dq K obsV = true)
    (hno : ∀ pc, Dch.mem pc → noEcall imgL.fetch pc = true)
    (hK0 : K.lookup ec = none) (hS0 : S.lookup ec = none)
    (hK1 : ∀ x : NoCompiler.Reg, x ≠ 0 → vAt K 0x8d3ec#64 (some x) = true →
      x ∈ Person.ConvGuard.certAlI.outs)
    (hS1 : ∀ (s : NoCompiler.State) (x : Word), (Spec.stackRegion s 104).mem x →
      inWin (wAt S 0x8d3ec#64) ((Person.ConvGuard.stepA s).reg Reg.sp) x)
    -- named: the hot region
    (hfast : FastEquiv E imgL imgR fullDom s0 Z K S (Prc Pt))
    -- entry facts: the changed bytes below 0x10f000, the stack above (guard_reads)
    (hZ : ∀ y : Word, Z y → y.toNat < 0x10f000)
    (hspPt : ∀ s, Pt Z s → Person.ConvGuard.SpHigh s)
    (hnore : ∀ lk : RV64Mixed.State, lk.integer.pc = 0x8d3ec#64 → ReachedM E imgL fullDom s0 lk →
      ∀ u, ReachedM E imgL Drc lk u → inP Drc u → ¬ Dc.mem u.integer.pc)
    -- the original program's
    (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) s0)
    (hterm : TermS (stepM E imgL) (inP fullDom) s0)
    (hcfiq : CfiHyp E imgL fullDom s0 Dq fnL.entry) (hcfic : CfiHyp E imgL fullDom s0 Dc ec)
    (hentryq : EntryHypE E imgL fullDom s0 Dq fnL.entry (sigPreRdV fnL Person.RqFastL4.fnR T) Z)
    (hentryc : EntryHypE E imgL fullDom s0 Dc ec (Prc Pt) Z)
    (hmiss : MissHypM E imgL fullDom s0 Dq Z)
    (hjump : DeadJumpHyp E imgL fullDom s0 K Xd)
    (hrd : DeadStackReadHyp E imgL fullDom s0 S Xr) (hjs : DeadStackJumpHyp E imgL fullDom s0 S Xj)
    (hexitq : ExitHyp E imgL fullDom s0 Dq K obsV)
    (hloc : EnvRegs E foot regs) (hsm : SysMissHyp E imgL fullDom s0 foot Z)
    (hsd : SysDeadHyp E imgL fullDom s0 regs K) (hss : SysStackHyp E imgL fullDom s0 foot S) :
    ∃ gs : List (SegW E imgL imgR fullDom s0 Z K S),
      Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
        (InvMW E imgL fullDom s0 Z K S gs) s0 r0 := by
  have hSq : S.lookup fnL.entry = none := by
    cases hk : S.lookup fnL.entry with
    | none => rfl
    | some _ => exact absurd (NoCompiler.Rel.ReplaceMixedOutOfPlace.dom_mem_append.mpr
        (.inr entry_dq)) (stackOk_mem hstack hk).1
  have hmissch : MissHypM E imgL fullDom s0 Dch Z := fun l hr hl hD => hmiss l hr hl
    (fun h => hD (NoCompiler.Rel.ReplaceMixedOutOfPlace.dom_mem_append.mpr (.inr h)))
  exact conv_hot E imgL imgR s0 r0 Z K S T Pt bindRqL bindRqR hinq entry_dq hSq hexitq hfast
    (guardFalseM_of E imgL imgR s0 Z K S Pt hZ hspPt bindI bindA bindJump hK0 hS0 hK1 hS1 hnore hfetch)
    dc_dq_disj (fun pc h1 h2 => hfetch pc h1 h2) ag0 hsafe hterm hcfiq hcfic hentryq hentryc hmiss
    (deadWStepHyp_of_scan hdead hjump hstack hmissch hrd hjs)
    (sysHypW_of_regs hloc hsm hsd hss hdead hno fetch_out)

end Person.ConvHot

#print axioms Person.ConvHot.conv_hot_image
