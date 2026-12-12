import Person.Requant.Region
import Person.Conv.Guard.Basic
import NoCompiler.Deployment.RV64.Liveness.DeadRegion
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # person detection with requant in place and ConvPerChannel hot-patched

The image (`conv/scripts/image.py` over the tool's `cand.elf`, `verify person-orig.elf:ConvPerChannel
conv_cand.s:nc_conv_patch --stack-zone 2400 --no-build`):
- requant (`0x8dbf4`, 140 bytes) replaced in place by the verified candidate (`Person.RqFastL4`);
- ConvPerChannel (`0x8d3e8`): its first instruction a jump to the candidate in a new segment at
  `0x10e000` (code `0x61c` bytes, then the trampoline at `0x10e61c`: the displaced
  `addi sp, sp, -352`, a jump to `0x8d3ec`). The candidate calls requant at `0x8dbf4`.

`conv_hot` is `refine_inPlace_hotPatch` for these domains: requant a region in place (`Dq`); the
hot patch entered at `0x8d3e8` (`Dc`: the jump and the new segment), run inside `Drc`
(ConvPerChannel's body and requant, which its fallback calls). Two hypotheses carry the region's
behaviour:
- `FastEquiv`: with the guard true, the patch's run matches the original's (P/V's `fast_equiv`);
- `GuardFalseM`: with the guard false, the patch reaches the trampoline and the original's body
  runs from there (`Person.ConvGuard.guard_false_img`).

`Hyp` (the structures the guard reads lie above its frame: the call site's layout) is part of the
hot region's entry precondition `Prc`, so it is among the entry obligations (`hentryc`).
-/

namespace Person.ConvHot
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64
open NoCompiler.Rel.Replacement.Safe (FaultFreeS TermS)
open Person.RqFastL4 (fnL obsV)

/-- ConvPerChannel's entry. -/
def ec : Word := 0x8d3e8

/-- The hot patch's own bytes: the entry jump and the new segment (code and trampoline). -/
def Dc : Dom := [(0x8d3e8, 4), (0x10e000, 0x624)]

/-- requant, replaced in place. -/
def Dq : Dom := regionDL fnL []

/-- Where the hot region runs: the patch, ConvPerChannel's body (the fallback) and requant. -/
def Drc : Dom := Dc ++ [(0x8d3ec, 0x8db84 - 0x8d3ec)] ++ Dq

/-- The hot region's guard over the machine state (`Person.ConvGuard.Guard`). -/
def GuardM (l : NoCompiler.ISA.RV64.Mixed.State) : Prop := Person.ConvGuard.Guard l.integer

/-- The hot region's entry precondition: `Hyp` and the typed entry facts `Pt`. -/
def Prc (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop :=
  fun Z s => Person.ConvGuard.Hyp s ∧ Pt Z s

section
variable (E : SysEnv) (imgL imgR : NoCompiler.ISA.RV64.Mixed.Image) (P : Dom) (s0 : NoCompiler.ISA.RV64.Mixed.State)
  (Z : Word → Prop) (K : DeadMap) (S : StackMap)
  (Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop)

/-- **The fast path** (P/V): from a reached entry of the patch with the guard true, every run of
    the original inside `Drc` is matched by a run of the patched image, the ends agreeing as the
    dead maps allow. -/
def FastEquiv : Prop :=
  ∀ l r, ReachedM E imgL P s0 l → Entry Dc ec l.integer → Pr Z l.integer → GuardM l →
    AgV (vAt K l.integer.pc) (zW Z S l) l r →
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom Drc u.integer) r r' ∧
        AgV (vSt K l') (zW Z S l') l' r'

/-- **The guard false**: the patched image reaches the trampoline's end (`rk`, at `0x8d3ec`)
    agreeing with the original after its first instruction (`lk`); from there both run the
    original's code (requant aside, a region of its own). -/
def GuardFalseM : Prop :=
  ∀ l r, ReachedM E imgL P s0 l → Entry Dc ec l.integer → Pr Z l.integer → ¬ GuardM l →
    AgV (vAt K l.integer.pc) (zW Z S l) l r →
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
      ∃ lk rk, Core.Run (stepM E imgL) (inP Drc) lk l' ∧
        Core.Steps (stepM E imgR) (fun u => inDom Drc u.integer) r rk ∧
        AgV (vSt K lk) (zW Z S lk) lk rk ∧ ReachedM E imgL P s0 lk ∧ AtEntry Dq fnL.entry lk ∧
        (∀ u, ReachedM E imgL Drc lk u → inP Drc u → ¬ Dq.mem u.integer.pc →
          imgL.fetch u.integer.pc = imgR.fetch u.integer.pc)
end

theorem dc_drc : ∀ pc, Dc.mem pc → Drc.mem pc := by
  intro pc h
  unfold Machine.Dom.mem at h ⊢
  simp only [Drc, List.any_append, h, Bool.true_or]

theorem dq_drc : ∀ pc, Dq.mem pc → Drc.mem pc := by
  intro pc h
  unfold Machine.Dom.mem at h ⊢
  simp only [Drc, List.any_append, h, Bool.or_true]

/-- **ConvHot.** For any images and dead maps: requant in place and ConvPerChannel hot-patched
    refine the original from `s0`, given the requant region's facts, the two hot-region facts, the
    images' agreement outside the two regions, and the scans. -/
theorem conv_hot (E : SysEnv) (imgL imgR : NoCompiler.ISA.RV64.Mixed.Image) (s0 r0 : NoCompiler.ISA.RV64.Mixed.State)
    (Z : Word → Prop) (K : DeadMap) (S : StackMap) (T : Typed.TokEnv)
    (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop)
    -- requant in place (as in `Person.Requant.InPlace`)
    (hbL : bindB imgL Person.RqFastL4.codeL = true) (hbR : bindB imgR Person.RqFastL4.codeR = true)
    (hinq : regionInOk imgR.fetch Dq K obsV = true) (heq : Dq.mem fnL.entry)
    (hSq : S.lookup fnL.entry = none)
    (hexitq : ExitHyp E imgL fullDom s0 Dq K obsV)
    -- the hot region: the two named facts
    (hfast : FastEquiv E imgL imgR fullDom s0 Z K S (Prc Pt))
    (hfalse : GuardFalseM E imgL imgR fullDom s0 Z K S (Prc Pt))
    (hdisj : ∀ pc, Dc.mem pc → ¬ Dq.mem pc)
    (hfetch : ∀ pc, ¬ Dc.mem pc → ¬ Dq.mem pc → imgL.fetch pc = imgR.fetch pc)
    (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) s0) (hterm : TermS (stepM E imgL) (inP fullDom) s0)
    -- checked by the tool (the image scans)
    (hcfiq : CfiHyp E imgL fullDom s0 Dq fnL.entry) (hcfic : CfiHyp E imgL fullDom s0 Dc ec)
    (hentryq : EntryHypE E imgL fullDom s0 Dq fnL.entry (sigPreRdV fnL Person.RqFastL4.fnR T) Z)
    (hentryc : EntryHypE E imgL fullDom s0 Dc ec (Prc Pt) Z)
    (hmiss : MissHypM E imgL fullDom s0 Dq Z) (hstep : DeadWStepHyp E imgL fullDom s0 Z K S)
    (hsys : SysHypW E imgL imgR fullDom s0 Z K S) :
    ∃ gs : List (SegW E imgL imgR fullDom s0 Z K S),
      Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP fullDom) (inP fullDom)
        (InvMW E imgL fullDom s0 Z K S gs) s0 r0 :=
  refine_inPlace_hotPatch (Person.RqFastL4.region_equiv T) hbL hbR hinq heq hSq hexitq
    GuardM dc_drc dq_drc hdisj (fun _ _ => fullDom_mem _) hfast hfalse hfetch ag0 hsafe hterm
    hcfiq hcfic hentryq hentryc hmiss hstep hsys

end Person.ConvHot
