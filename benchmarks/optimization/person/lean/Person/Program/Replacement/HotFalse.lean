import Person.Program.Replacement.Hot
import Person.Conv.Guard.Image
import Person.Conv.Guard.Read
import NoCompiler.Deployment.RV64.OutOfPlace.Basic
open NoCompiler.ISA.RV64.Rel

/-! # ConvHot: the guard false (`GuardFalseM`)

`guardFalseM_of`: the hot region's false branch, from `Person.ConvGuard.guard_false_img` (the
patch, the guard and the trampoline end as the original's first instruction does), the images
binding the codes (the new segment in `imgR`, the original's first word in `imgL`, the entry jump),
and the maps at the two pcs: at the entry `0x8d3e8` neither the dead map nor the stack map has an
entry (both start at the return sites and never enter the region), so the two states agree there
on every register and on memory outside `Z`; at `0x8d3ec` the dead map keeps only the certificate's outputs (`t0..t6` dead) and the
stack map's window covers the 104 bytes below the entry `sp` (the frames the patch and the guard
left). `hnore`: the original's body, from `0x8d3ec`, never runs the patch's bytes again (no
recursion into ConvPerChannel), so the images agree wherever it runs but requant.

The guard's facts (`Hyp`, `Guard`) are the same on the image's state
(`Person.ConvGuard.guard_reads`): the guard reads only the argument structures and the stack
arguments, at most 24 bytes above `sp`-bounded bases, so with `sp ≥ 0x10f000` (`hspPt`, an entry
fact) and every changed byte below `0x10f000` (`hZ`) it reads none of them.
-/

namespace Person.ConvHot
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64
open NoCompiler.Deployment.RV64.OutOfPlace.Zone (jal_step bindJumpB)
open Person.ConvGuard (codeI DI eI codeA DA eA certAlI guard_false_img stepA stepA_pc codeA_run)

/-- A finished run's suffix: a run inside `D1 ⊆ D2` from `a` to `b`, and one inside `D2` from `a`
    to `c`, a deterministic step: `D2`'s run goes on from `b` to `c`. -/
theorem run_suffix {σ : Type} {S : σ → σ → Prop} {D1 D2 : σ → Prop} (hdet : Core.Det S D2)
    (hsub : ∀ u, D1 u → D2 u) {a b c : σ} (r1 : Core.Run S D1 a b) (r2 : Core.Run S D2 a c) :
    Core.Run S D2 b c := by
  revert r2
  induction r1 with
  | done _ => exact id
  | step hin st _ ih =>
    intro r2
    cases r2 with
    | done h => exact absurd (hsub _ hin) h
    | step _ st2 rest2 =>
      have e := hdet _ _ _ (hsub _ hin) st st2
      subst e
      exact ih rest2

theorem steps_of_run {σ : Type} {S : σ → σ → Prop} {D1 D2 : σ → Prop} (hsub : ∀ u, D1 u → D2 u)
    {a b : σ} (r : Core.Run S D1 a b) : Core.Steps S D2 a b := by
  induction r with
  | done _ => exact .refl _
  | step hin st _ ih => exact .step (hsub _ hin) st ih

theorem di_dc (x : Word) (h : DI.mem x) : Dc.mem x := by
  simp only [DI, Dc, Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq] at h ⊢
  right; rcases h with h | h | h <;> bv_omega

theorem da_dc (x : Word) (h : DA.mem x) : Dc.mem x := by
  simp only [DA, Dc, Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq] at h ⊢
  left; exact h

theorem ec_dc : Dc.mem ec := by decide

theorem dq_out : ¬ Dq.mem 0x8d3ec#64 := by native_decide

/-- **The guard false**, from the checks at the image. -/
theorem guardFalseM_of (E : SysEnv) (imgL imgR : NoCompiler.ISA.RV64.Mixed.Image) (s0 : NoCompiler.ISA.RV64.Mixed.State)
    (Z : Word → Prop) (K : DeadMap) (S : StackMap)
    (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop)
    (hZ : ∀ y : Word, Z y → y.toNat < 0x10f000)
    (hspPt : ∀ s, Pt Z s → Person.ConvGuard.SpHigh s)
    (hbI : bindB imgR codeI = true) (hbA : bindB imgL codeA = true)
    (hjmp : bindJumpB imgR ec eI = true)
    (hK0 : K.lookup ec = none) (hS0 : S.lookup ec = none)
    (hK1 : ∀ x : NoCompiler.Reg, x ≠ 0 → vAt K 0x8d3ec#64 (some x) = true → x ∈ certAlI.outs)
    (hS1 : ∀ (s : NoCompiler.ISA.RV64.State) (x : Word), (NoCompiler.ISA.RV64.Spec.stackRegion s 104).mem x →
      inWin (wAt S 0x8d3ec#64) ((stepA s).reg Reg.sp) x)
    (hnore : ∀ lk : NoCompiler.ISA.RV64.Mixed.State, lk.integer.pc = 0x8d3ec#64 → ReachedM E imgL fullDom s0 lk →
      ∀ u, ReachedM E imgL Drc lk u → inP Drc u → ¬ Dc.mem u.integer.pc)
    (hfetch : ∀ pc, ¬ Dc.mem pc → ¬ Dq.mem pc → imgL.fetch pc = imgR.fetch pc) :
    GuardFalseM E imgL imgR fullDom s0 Z K S (Prc Pt) := by
  intro l r reach hent hpr hng ag l' run
  -- at the entry: every register, and memory outside `Z`
  have hV : vAt K l.integer.pc = fun _ => true := by
    rw [hent.pc]; funext x; simp [vAt, hK0]
  have hW : wAt S l.integer.pc = [] := by rw [hent.pc]; exact wAt_none hS0
  have ag' : AgV (fun _ => true) Z l r := by
    rw [hV] at ag
    refine agV_monoZ (fun x h => ?_) ag
    rcases h with h | h
    · exact h
    · rw [hW] at h; exact absurd h inWin_nil
  have hi := agV_int ag'
  have hreg : ∀ x, l.integer.reg x = r.integer.reg x := fun x => hi.reg (some x) rfl
  have hmemZ : ∀ y, ¬ Z y → l.integer.mem y = r.integer.mem y := hi.mem
  obtain ⟨h0r, htrr, hexr, hextr⟩ := agV_parts ag'
  have hrpc : r.integer.pc = ec := (agV_pc ag').symm.trans hent.pc
  have hrlive : r.integer.exit = none := hexr ▸ hent.live
  have hra : r.integer.reg Reg.ra = l.integer.reg Reg.ra := (hreg _).symm
  have hsp : r.integer.reg Reg.sp = l.integer.reg Reg.sp := (hreg _).symm
  obtain ⟨hhr, hgiff⟩ := Person.ConvGuard.guard_reads hreg
    (fun y hy => hmemZ y fun hz => absurd (hZ y hz) (by omega)) (hspPt _ hpr.2) hpr.1
  have hgr : ¬ Person.ConvGuard.Guard l.integer → ¬ Person.ConvGuard.Guard r.integer :=
    fun h g => h (hgiff.mpr g)
  -- the integer runs, from the image's state
  have hrel : RelEntry DI DA (r.integer.setPc eI) :=
    ⟨hrlive, fun h => hent.ret (di_dc _ (hra ▸ h)), fun h => hent.ret (da_dc _ (hra ▸ h)),
      hra ▸ hent.retAligned⟩
  obtain ⟨g, j, hg, hj, hob⟩ :=
    guard_false_img (r.integer.setPc eI) rfl hrel hhr (hgr hng) (hsp ▸ hent.sp)
      (hra ▸ hent.retAligned)
  have hpcA : r.integer.pc = eA := hrpc
  have hsA : (r.integer.setPc eI).setPc eA = r.integer := by
    cases h : r.integer
    rw [h] at hpcA
    simp only [NoCompiler.ISA.RV64.State.setPc] at hpcA ⊢
    rw [hpcA]
  rw [hsA] at hj
  have hjA : j = stepA r.integer := codeA_run hpcA hrlive hj
  subst hjA
  -- the original's first step
  have hpcL : l.integer.pc = eA := hent.pc
  have hjL : Run codeA DA l.integer (stepA l.integer) := by
    obtain ⟨j', hj'⟩ := runsWith_sound (decArithWith_sound (refutesT_sound
      Person.ConvGuard.certA.table Person.ConvGuard.certA.search)) Person.ConvGuard.runs_A
      (s := l.integer) hpcL hent.live (fun h => hent.ret (da_dc _ h)) hent.retAligned
      (fun f hf => by cases hf)
    exact (codeA_run hpcL hent.live hj') ▸ hj'
  have runA : Core.Run (stepM E imgL) (fun u => inDom DA u.integer) l
      { l with integer := stepA l.integer } :=
    run_lift (E := E) hbA l (run_iff_core.mp hjL)
  have hlk : Core.Run (stepM E imgL) (inP Drc) { l with integer := stepA l.integer } l' :=
    run_suffix (stepM_det E imgL _) (fun u h => ⟨dc_drc _ (da_dc _ h.1), h.2⟩) runA run
  have hreach : ReachedM E imgL fullDom s0 { l with integer := stepA l.integer } :=
    reach.trans (steps_of_run (fun u h => ⟨fullDom_mem _, h.2⟩) runA)
  -- the patched image: the entry jump, the patch, the guard and the trampoline
  have hr1 : stepM E imgR r { r with integer := r.integer.setPc eI } :=
    jal_step hjmp hrlive hrpc
  have runI : Core.Run (stepM E imgR) (fun u => inDom DI u.integer)
      { r with integer := r.integer.setPc eI } { r with integer := g } :=
    run_lift (E := E) hbI { r with integer := r.integer.setPc eI } (run_iff_core.mp hg)
  have hlive : (stepA l.integer).exit = none := hent.live
  refine ⟨{ l with integer := stepA l.integer }, { r with integer := g }, hlk,
    .step ⟨dc_drc _ (hrpc ▸ ec_dc), hrlive⟩ hr1
      (steps_of_run (fun u h => ⟨dc_drc _ (di_dc _ h.1), h.2⟩) runI), ?_, hreach,
    fun _ hD => absurd hD (by rw [show (stepA l.integer).pc = 0x8d3ec#64 from stepA_pc _]; exact dq_out),
    fun u ru hu hq => hfetch _ (hnore _ (stepA_pc _) hreach u ru hu) hq⟩
  -- the ends agree as the maps allow at `0x8d3ec`
  obtain ⟨hpc, hex, htr, hregO, hmem⟩ := hob
  have h2 : l.integer.regs 2 = r.integer.regs 2 := by simpa [NoCompiler.ISA.RV64.State.reg] using hreg 2
  have hstepReg : ∀ x, (stepA l.integer).reg x = (stepA r.integer).reg x := by
    intro x
    by_cases hx : x = 0
    · simp [NoCompiler.ISA.RV64.State.reg, hx]
    · have hx' : l.integer.regs x = r.integer.regs x := by simpa [NoCompiler.ISA.RV64.State.reg, hx] using hreg x
      by_cases hx2 : x = 2
      · subst hx2
        simp [stepA, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.reg, NoCompiler.ISA.RV64.State.upd, h2]
      · simp [stepA, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.reg, NoCompiler.ISA.RV64.State.upd, hx, hx2, hx']
  have h0 : g.regs 0 = (stepA l.integer).regs 0 := by
    rw [run_regs0 (run_iff_core.mp hg)]
    simp [stepA, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.upd, h0r]
  refine agV_of ⟨fun x hx => ?_, fun _ _ => rfl, fun a ha => ?_, ?_, ?_⟩ hextr
  · cases x with
    | none => rfl
    | some x =>
      have hx' : vAt K 0x8d3ec#64 (some x) = true := by
        simpa [vSt, hlive, stepA_pc] using hx
      by_cases hz : x = 0
      · subst hz; simp [NoCompiler.ISA.RV64.State.reg]
      exact (hstepReg x).trans (hregO x (hK1 x hz hx')).symm
  · have hnz : ¬ Z a := fun h => ha (Or.inl h)
    have hns : ¬ (NoCompiler.ISA.RV64.Spec.stackRegion (r.integer.setPc eI) 104).mem a := by
      intro hs
      apply ha; right
      show inWin (wAt S (stepA l.integer).pc) ((stepA l.integer).reg Reg.sp) a
      rw [stepA_pc, hstepReg]
      exact hS1 r.integer a hs
    show (stepA l.integer).mem a = g.mem a
    rw [hmem a hns]
    show l.integer.mem a = r.integer.mem a
    exact hmemZ a hnz
  · show (stepA l.integer).pc = g.pc
    rw [hpc, stepA_pc, stepA_pc]
  · show ((stepA l.integer).regs 0, (stepA l.integer).trace, (stepA l.integer).exit) =
      (g.regs 0, g.trace, g.exit)
    rw [h0, htr, hex]
    show (_, l.integer.trace, l.integer.exit) = (_, r.integer.trace, r.integer.exit)
    rw [htrr, hexr]

end Person.ConvHot
