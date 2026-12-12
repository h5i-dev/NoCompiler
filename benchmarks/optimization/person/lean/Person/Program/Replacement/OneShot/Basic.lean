import Person.Requant.Hot
import Person.Program.Replacement.HotMain
import Person.Program.Replacement.NoReenter

/-!
# conv + requant in one step, requant's side from scans

`conv_rq_oneshot`: `Person.ConvHot.conv_hot_imageW` from any start at the original's entry point
(the original file or the one with the rewritten program header), requant's
obligations discharged by the kernel-checked scans (as in `Person.Requant.FullKernel`) under the hot
patch's maps (`HotScansQ`): H-cfi, H-entry and H-exit for requant come from the scans and H-dyn,
H-call, H-callsp, H-pre; its entry has no stack window in these maps (`hSq`). What stays: conv's hot region (`hfast`, the guard-false facts),
the hot patch's own original-program obligations, and requant's H-dyn, H-call, H-callsp, H-pre.
-/

set_option maxRecDepth 200000

namespace Person.Program.Replacement.OneShot.Basic
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Program.Original (elfL imgL)
open Person.RqFastL4 (fnL fnR)
open Person.Requant.Hot (obsVq obsVq_le)
open Person.Requant.Full (hzero cfi_all reg_all exits_all hent)
open Person.ConvHot (Dc Dq Drc Dch ec Prc FastEquiv)
open Person.Generated.HotPatch.ScansRequant (K S Xd Xr Xj)

theorem dq_eq : Dq = regionDL fnL [] := rfl

section
variable {s0 : NoCompiler.ISA.RV64.Mixed.State} (hpc0 : s0.integer.pc = 0x8341c)
include hpc0

theorem pc0 : ¬ (regionDL fnL []).mem s0.integer.pc := by
  rw [hpc0, Person.L4Fast.region_mem]; decide

theorem atEntryS : AtEntry (regionDL fnL []) fnL.entry s0 := fun _ h => absurd h (pc0 hpc0)
theorem h0S : EntInv (regionDL fnL []) fnL.entry s0 := fun _ hD => absurd hD (pc0 hpc0)
theorem h0rS (C : List Word) : RaInv (regionDL fnL []) C s0 := fun _ hD => absurd hD (pc0 hpc0)
end

theorem conv_rq_oneshot (E : SysEnv) (s0 : NoCompiler.ISA.RV64.Mixed.State) (hpc0 : s0.integer.pc = 0x8341c)
    (r0 : NoCompiler.ISA.RV64.Mixed.State) (Z : Word → Prop) (T : Typed.TokEnv)
    (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop)
    (foot : NoCompiler.ISA.RV64.State → Word → Prop) (regs : NoCompiler.ISA.RV64.State → List NoCompiler.Reg)
    -- checked by the tool: the hot patch's scans
    (hdead : deadOkXO imgL.fetch Dc Dq K Xd = true)
    (hstack : stackOk imgL.fetch Dc K S Xr Xj = true)
    (hno : ∀ pc, Dch.mem pc → noEcall imgL.fetch pc = true)
    (hK0 : K.lookup ec = none) (hS0 : S.lookup ec = none)
    (hK1 : ∀ x : NoCompiler.Reg, x ≠ 0 → vAt K 0x8d3ec#64 (some x) = true →
      x ∈ Person.ConvGuard.certAlI.outs)
    (hS1 : ∀ (s : NoCompiler.ISA.RV64.State) (x : Word), (NoCompiler.ISA.RV64.Spec.stackRegion s 104).mem x →
      inWin (wAt S 0x8d3ec#64) ((Person.ConvGuard.stepA s).reg Reg.sp) x)
    -- named: conv's hot region
    (hfast : FastEquiv E imgL Person.ConvHot.imgR fullDom s0 Z K S (Prc Pt))
    (hZ : ∀ y : Word, Z y → y.toNat < 0x10f000)
    (hspPt : ∀ s, Pt Z s → Person.ConvGuard.SpHigh s)
        (ag0 : AgM Z s0 r0)
    -- requant: the original program's
    (hdyn : DynHyp E imgL fullDom s0 (regionDL fnL []) fnL.entry)
    (hcall : CallHyp E imgL fullDom s0 (regionDL fnL []) fnL.entry
      Person.Generated.Scan.Hyps.callSites)
    (hcallsp : CallSpHyp E imgL fullDom s0 Person.Generated.Scan.Hyps.callSites)
    (hpre : PreHyp E imgL fullDom s0 fnL T)
    -- conv: the original program's
    (hcfic : CfiHyp E imgL fullDom s0 Dc ec)
    (hcallc : CallHyp E imgL fullDom s0 Dc ec Person.Program.Replacement.NoReenter.convCalls)
    (hentryc : EntryHypE E imgL fullDom s0 Dc ec (Prc Pt) Z)
    (hmiss : MissHypM E imgL fullDom s0 [] Z)
    (hjump : DeadJumpHyp E imgL fullDom s0 K Xd)
    (hrd : DeadStackReadHyp E imgL fullDom s0 S Xr)
    (hjs : DeadStackJumpHyp E imgL fullDom s0 S Xj)
    (hloc : EnvRegs E foot regs)
    (hsm : SysMissHyp E imgL fullDom s0 foot Z)
    (hsd : SysDeadHyp E imgL fullDom s0 regs K)
    (hss : SysStackHyp E imgL fullDom s0 foot S) :
    ∃ gs : List (SegW E imgL Person.ConvHot.imgR fullDom s0 Z K S),
      Core.CondTotalRefine (stepM E imgL) (stepM E Person.ConvHot.imgR) (inP fullDom)
        (inP fullDom) (InvMW E imgL fullDom s0 Z K S gs)
        s0 r0 := by
  have hSq : S.lookup fnL.entry = none := by native_decide
  have hscan := cfi_all Person.Requant.FullKernel.hscan
  have hreg := reg_all Person.Requant.FullKernel.hreg
  have hcalls : ∀ pc ∈ Person.Generated.Scan.Hyps.callSites, callOk imgL.fetch (regionDL fnL []) pc = true :=
    List.all_eq_true.mp Person.Requant.FullKernel.hcalls
  have hcfiq : CfiHyp E imgL fullDom s0 (regionDL fnL []) fnL.entry :=
    cfiHyp_of_scan (fun pc => cfiOk_strict _ hzero (hscan pc)) (atEntryS hpc0) hdyn
  have hexitsH : scan4 (exitOk imgL.fetch (regionDL fnL []) K obsVq) fnL.entry 35 = true := by
    rw [Person.Program.Original.fetchL, Person.Requant.Full.region_eq]; exact Person.Requant.Hot.exit_scan
  have hinR : regionInOkR Person.ConvHot.imgR.fetch Dq Person.Requant.Hot.Kc obsVq = true := by
    rw [Person.ConvHot.fetchR, dq_eq, Person.Requant.Full.region_eq]; exact Person.Requant.Hot.in_scan
  have hregR : ∀ pc, Dq.mem pc → (pc - fnL.entry).toNat % 4 = 0 →
      regionOk Person.ConvHot.imgR.fetch Dq fnL.entry pc = true := by
    intro pc hD ha
    have hm := (Person.L4Fast.region_mem pc).mp hD
    rw [Person.ConvHot.fetchR, dq_eq, Person.Requant.Full.region_eq,
      show fnL.entry = 0x8dbf4 from rfl] at *
    exact scan4_sound Person.Requant.Hot.reg_scan pc (by omega) ha
  have hinq : InCongrE E Person.ConvHot.imgR Dq fnL.entry K obsVq :=
    inCongrE_of_ret hinR hregR Person.Requant.Hot.kc_le
  have hentryq := entryHypE_typed (Z := Z)
    (entryHyp_of_scanP T hcfiq hscan hzero hreg hcalls hpre hent (h0S hpc0) hcall hcallsp)
    (rdHyp_of_noFp _ _ _ _ Person.L4Fast.noFp_ok)
  have hexitq := exitHyp_of_scan hcfiq hscan hzero hreg hcalls (h0S hpc0) (h0rS hpc0 _) hcall hcallsp
    (exits_all hexitsH) Person.Requant.Hot.ret_ok
  exact Person.ConvHot.conv_hot_imageW E _ r0 Z K S T Pt Xd Xr Xj foot regs obsVq obsVq_le hdead hstack hinq hno
    hK0 hS0 hK1 hS1 hfast hZ hspPt (Person.Program.Replacement.NoReenter.hnore_of hcfic hcallc)
    (.inl hSq)
    ag0 hcfiq hcfic hentryq hentryc hmiss hjump hrd hjs hexitq hloc hsm hsd hss

end Person.Program.Replacement.OneShot.Basic
