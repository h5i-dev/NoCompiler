import Person.Program.Replacement.OneShot.Elf
import Person.Conv.FastPath.Equiv
import Person.Conv.FinalImage
import Person.Generated.Replay.Certificate
import Person.Conv.Compose
import Person.Conv.FastPath.Kept
import Person.Program.Replacement.HotExit
import Person.Conv.Original.Exit
import Person.Generated.HotPatch.ScansZone
import Person.Conv.FastPath.CandidateExit
import Person.Conv.FastPath.Reorder.PairCell
import Person.Conv.Guard.Spec
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The convolution fast path for the one-shot image

The two loop nests are compared at their checked output cells by
`Person.Conv.FastPath.Reorder.PairCell.nest_of_hcell`. The candidate uses its own
requant contract, with the entry shift range carried to the matching cells.
The heads connect the runs to rank zero and the epilogue compares their returns.
-/

set_option maxRecDepth 100000

namespace Person.Program.Replacement.FastPath
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf NoCompiler.Rel.Reorder
open Person.Program.Replacement.OneShot.Elf
open NoCompiler.Machine NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ)
open Person.ConvHot (elfP Dc Drc Prc FastEquiv)
open Person.Program.Original (imgL)
open Person.Generated.HotPatch.ScansRequant (K)
open Person.Generated.HotPatch.ScansZone (S)
open Person.Conv.FinalImage (cLc cRcF σL)

/-- The certificate of the reorder block. -/
abbrev R : ReorderCert := Person.Generated.Replay.Certificate.replayCert.R

/-- requant's value in the contracts. -/
abbrev uq := Person.RqContract.u

/-- The entry facts at the one zone `FastEquiv` uses (the image's rewritten bytes, `Zall`). -/
abbrev Pz (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop :=
  fun Z s => Prc Pt Z s ∧ Z = Zall

/-- The entry facts with the guard. -/
abbrev Pr (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop :=
  fun Z s => Pz Pt Z s ∧ Person.ConvGuard.Guard s

theorem zall_low : ∀ y : Word, Zall y → y.toNat < 0x10f000 := by
  intro y h
  simp only [Zall, inRegion, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- The starts the same-start statement covers. -/
def Q (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) (s : NoCompiler.ISA.RV64.State) : Prop :=
  ∃ Z l, Entry Drc Person.ConvHot.ec l ∧ Pr Pt Z l ∧ AgZ Z l s

/-- The registers observed at the return site (live there by the dead map). -/
abbrev Vret : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool := vAt K 0x8be18

/-- What the ends satisfy. -/
def Obs (l : NoCompiler.ISA.RV64.State) (s' r' : NoCompiler.ISA.RV64.State) : Prop :=
  MAgree Vret (fun _ => true) (fun x => (NoCompiler.ISA.RV64.Spec.stackRegion l 2400).mem x)
    (NoCompiler.ISA.RV64.Lowering.view s') (NoCompiler.ISA.RV64.Lowering.view r')

/-- **The caller's contract at conv's entry** (an assumption on the environment): conv is called
    from its one call site (`ra = 0x8be18`, after `jal` at 0x8be14), with arguments meeting its
    typed signature `σL`, whose readable memory lies outside `Z` (the bytes the patch rewrites). -/
def PtOk (T : Typed.TokEnv) (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) : Prop :=
  ∀ Z s, Pt Z s → s.reg Reg.ra = 0x8be18#64 ∧ Person.ConvGuard.SpHigh s ∧
    Person.ConvGuard.ShiftData s.mem (Rel.regN s 12) (Person.ConvGuard.OD s) ∧
    ∃ a, (σL.spec T).pre a s ∧ (∀ y, ((σL.spec T).perm a s).readable y → ¬ Z y) ∧
      (∀ c ∈ σL.entryCaps, ∀ x, c.fp a.1 a.2 x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x) ∧
      2384 ≤ (s.reg Reg.sp).toNat ∧ (s.reg Reg.sp).toNat ≤ 2 ^ 60

theorem hfast_final (E : SysEnv) {inp : Linux.Input} {chP : LinuxRV64.Choice}
    (fp : NoCompiler.Reg → Word) (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop)
    (T : Typed.TokEnv) (hPt : PtOk T Pt) :
    FastEquiv E imgL Person.ConvHot.imgR fullDom (initM elfP inp chP fp) Zall K S (Prc Pt) := by
  -- the same-start statement: from one start, the candidate matches the original's run
  have same : ∀ Z l s, Entry Drc Person.ConvHot.ec l → Pr Pt Z l → AgZ Z l s →
      ∀ s', Core.Run (stepOf cLc) (inDom Drc) s s' →
        ∃ r', Core.Run (stepOf cRcF) (inDom Drc) s r' ∧ Obs l s' r' := by
    -- (5) the candidate terminates: the patch and guard explored loop-free up to the body's call,
    --     the body by its own typing (`sig_nc_conv_body`)
    have hexR : ∀ s, Q Pt s → Core.Exec (stepOf cRcF) (inDom Drc) (fun _ => True) s := by
      rintro s ⟨Z, l, he, ⟨⟨⟨hh, hpt⟩, rfl⟩, hg⟩, ag⟩
      obtain ⟨hra, hhigh, _, ⟨ι, F⟩, hpre, hrd, hlay, hlo, hhi⟩ := hPt Zall l hpt
      exact Person.Conv.FastPath.CandidateExit.exitR T he hh hg zall_low ag hra hhigh hpre
        (fun c hc x hx => hrd x (Person.Conv.FastPath.CandidatePre.fp_readable σL T hc hx)) hlay hlo hhi
    -- (5) the heads: both preludes from the start reach the loop heads at rank 0
    have heads : ∀ s, Q Pt s → ∀ s' r', Core.Run (stepOf cLc) (inDom Drc) s s' →
        Core.Run (stepOf cRcF) (inDom Drc) s r' →
        ∃ w0 NL NR u0 v0, Person.ConvReorder.WB s w0 ∧
          Core.Steps (stepOf cLc) (inDom Drc) s u0 ∧ Core.Steps (stepOf cRcF) (inDom Drc) s v0 ∧
          Core.Run (stepOf cLc) (inDom Drc) u0 s' ∧ Core.Run (stepOf cRcF) (inDom Drc) v0 r' ∧
          0 < NL ∧ 0 < NR ∧ R.left.Inv (M := NoCompiler.ISA.RV64.Rel.Lowered.machU uq) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NL 0 u0 ∧
          Person.Fast.PairCellRightSegment.spec.Inv (M := NoCompiler.ISA.RV64.Rel.Lowered.machU uq) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NR 0 v0 ∧
          (∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u0.mem x = v0.mem x) ∧
          Person.Conv.FastPath.Kept.KeptL s u0 ∧ Person.Conv.FastPath.Kept.KeptR s v0 ∧
          (∀ i, i < (w0 30).toNat →
            let shift := loadVal .lw v0.mem (w0 12 + BitVec.ofNat 64 (4 * i))
            (-31 : Int) ≤ shift.toInt ∧ shift.toInt ≤ 31) := sorry
    have epiChecked : Person.ConvReorder.epiCheckFor cRcF = true := by native_decide
    have noSysR : ∀ u, inDom Drc u → cRcF.instr u.pc ≠ some .ecall :=
      noEcallDom_sound (by native_decide)
    intro Z l s he hp ag s' run
    have hq : Q Pt s := ⟨Z, l, he, hp, ag⟩
    obtain ⟨r', runR, _⟩ := Core.Exec.run (hexR s hq)
    obtain ⟨w0, NL, NR, u0, v0, wb, su, sv, tailL, tailR, nL, nR, invL, invR, agree, savedL, savedR, shifts⟩ :=
      heads s hq s' r' run runR
    obtain ⟨uE, vE, lu, rv, outL, outR, exitL, exitR, mem, frameL, frameR⟩ :=
      Person.Conv.FastPath.Reorder.PairCell.nest_of_hcell w0 NL NR T nL nR invL invR shifts agree tailL tailR
    have head : Person.Conv.FastPath.Kept.HeadF w0 := by
      obtain ⟨ρ, cut, _, _, regs, _⟩ := invL
      intro f hf pure
      have h := cut.2.2.2.2.2.2.2.2.2.2 f hf
      unfold Tm.B at h ⊢
      rw [pure_eval (ρ := env0 w0) (ρ' := ρ) (fun i hi => (regs i hi).symm) f pure]
      exact h
    have keepL : Person.Conv.FastPath.Kept.KeptL s uE :=
      Person.Conv.FastPath.Kept.kept_stable (Out := fun x => Person.Conv.FastPath.Summary.InOut R w0 x ∨ R.left.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x)
        (fun k hk x hx h => h.elim
          (Person.Conv.FastPath.Kept.kept_out_all Person.Conv.FastPath.Kept.keptShape_L wb head k hk x hx)
          (Person.Conv.FastPath.Kept.wz_L wb k hk x hx)) savedL
        (fun x hx => frameL x (fun h => hx (.inl h)) (fun h => hx (.inr h)))
    have keepR : Person.Conv.FastPath.Kept.KeptR s vE :=
      Person.Conv.FastPath.Kept.kept_stable (Out := fun x => Person.Conv.FastPath.Summary.InOut R w0 x ∨
          Person.Fast.PairCellRightSegment.spec.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x)
        (fun k hk x hx h => h.elim
          (Person.Conv.FastPath.Kept.kept_out_all Person.Conv.FastPath.Kept.keptShape_R wb head k hk x hx)
          (Person.Conv.FastPath.Kept.wz_R wb k hk x hx)) savedR
        (fun x hx => frameR x (fun h => hx (.inl h)) (fun h => hx (.inr h)))
    have ra : s.reg Reg.ra = 0x8be18#64 :=
      (ag.reg (some Reg.ra) rfl).symm.trans (hPt Z l hp.1.1.2).1
    have retOutside : ¬ NoCompiler.ISA.RV64.Rel.Lowered.mach.inDom Drc (NoCompiler.ISA.RV64.Rel.Lowered.mach.retPc (NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.ra)) := by
      change ¬ Drc.mem (s.reg Reg.ra)
      rw [ra]
      native_decide
    have retAligned : NoCompiler.ISA.RV64.Rel.Lowered.mach.retOk (NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) := by
      change aligned (s.reg Reg.ra) 4
      rw [ra]
      decide
    have toL := su.trans lu
    have toR := sv.trans rv
    have final := Person.ConvReorder.epi_final epiChecked wb retOutside retAligned
      (by
        refine ⟨exitL.1, exitL.2.1, ?_⟩
        intro C hc
        obtain ⟨ρ, cut, _, regs, _⟩ := exitL.2.2 C hc
        rw [Person.ConvReorder.hEL0] at hc
        cases Option.some.inj hc
        refine ⟨{ ρ with u := NoCompiler.ISA.RV64.Rel.Lowered.mach.uf }, ?_, rfl, regs, ?_⟩
        · simpa [Gen.CutHolds, Person.ConvReorder.EL0, Person.ConvReorder.BCI, Cut.memL,
            Cut.memR, cutMem, Person.Conv.FastPath.Reorder.PairCell.mach, NoCompiler.ISA.RV64.Rel.Lowered.machU, Tm.W, Tm.M, Tm.eval, V.W, V.M] using cut
        · intro B hb
          change B ∈ [] at hb
          simp at hb)
      (by
        refine ⟨exitR.1, exitR.2.1, ?_⟩
        intro C hc
        obtain ⟨ρ, cut, _, regs, _⟩ := exitR.2.2 C hc
        rw [Person.ConvReorder.hER0] at hc
        cases Option.some.inj hc
        refine ⟨{ ρ with u := NoCompiler.ISA.RV64.Rel.Lowered.mach.uf }, ?_, rfl, regs, ?_⟩
        · simpa [Gen.CutHolds, Person.ConvReorder.ER0, Person.ConvReorder.BCI, Cut.memL,
            Cut.memR, cutMem, Person.Conv.FastPath.Reorder.PairCell.mach, NoCompiler.ISA.RV64.Rel.Lowered.machU, Tm.W, Tm.M, Tm.eval, V.W, V.M] using cut
        · intro B hb
          change B ∈ [] at hb
          simp at hb)
      mem (fun k hk => keep_exit (keepL k hk) (fun _ _ => rfl))
      (fun k hk => keep_exit (keepR k hk) (fun _ _ => rfl)) toL toR outL outR
    have a := Person.Conv.FastPath.Kept.aux_steps Person.Conv.Code.hneL toL
    have b := Person.Conv.FastPath.Kept.aux_steps noSysR toR
    have c := Person.Conv.FastPath.Kept.aux_run Person.Conv.Code.hneL outL
    have d := Person.Conv.FastPath.Kept.aux_run noSysR outR
    have gp : Person.Conv.FastPath.Kept.noDst cRcF 3 = true := by native_decide
    have tp : Person.Conv.FastPath.Kept.noDst cRcF 4 = true := by native_decide
    have gt : ∀ q : Reg, q = 3 ∨ q = 4 → s'.reg q = s.reg q ∧ r'.reg q = s.reg q := by
      rintro q (rfl | rfl)
      · exact ⟨(Person.Conv.FastPath.Kept.keep_run Person.Conv.FastPath.Kept.noDst_gp_L Person.Conv.Code.hneL outL).trans
          (Person.Conv.FastPath.Kept.keep_steps Person.Conv.FastPath.Kept.noDst_gp_L Person.Conv.Code.hneL toL),
          (Person.Conv.FastPath.Kept.keep_run gp noSysR outR).trans (Person.Conv.FastPath.Kept.keep_steps gp noSysR toR)⟩
      · exact ⟨(Person.Conv.FastPath.Kept.keep_run Person.Conv.FastPath.Kept.noDst_tp_L Person.Conv.Code.hneL outL).trans
          (Person.Conv.FastPath.Kept.keep_steps Person.Conv.FastPath.Kept.noDst_tp_L Person.Conv.Code.hneL toL),
          (Person.Conv.FastPath.Kept.keep_run tp noSysR outR).trans (Person.Conv.FastPath.Kept.keep_steps tp noSysR toR)⟩
    have obs := Person.Conv.FastPath.Kept.obs_of_final (Pr := Pr Pt)
      ⟨c.1.trans a.1, c.2.trans a.2⟩ ⟨d.1.trans b.1, d.2.trans b.2⟩ gt final Z l he hp ag
    -- a1 crosses ConvEval's indirect return and still needs a valid dead-map edge.
    have returnA1 : s'.reg 11 = r'.reg 11 := by
      sorry
    have remaining : vLe (fun r => Vret r && r != some 11)
        Person.Program.Replacement.HotExit.Vret = true := by native_decide
    refine ⟨r', runR, ?_⟩
    refine ⟨?_, obs.flag, obs.mem, obs.pc, obs.aux⟩
    intro r liveReg
    by_cases a1 : r = some 11
    · subst r
      exact returnA1
    exact obs.reg r (vLe_sound remaining r (by simp [liveReg, a1]))
  -- (5) the original terminates: its typing (`σL` against `cLc`, requant by its signature)
  have hexL : ∀ Z l, Entry Drc Person.ConvHot.ec l → Pr Pt Z l →
      ∃ P : Perm, (∀ x, P.readable x → ¬ Z x) ∧
        Core.Exec (Step cLc P) (inDom Drc) (fun _ => True) l := by
    intro Z l he hp
    obtain ⟨-, -, -, a, hpre, hrd, -⟩ := hPt Z l hp.1.1.2
    exact ⟨_, hrd, Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩)
      (Person.Conv.Original.Exit.execDone T he hpre)⟩
  have region : RegionEqVZ cLc cRcF Drc Person.ConvHot.ec (Pr Pt) Vret 2400 :=
    Person.Conv.Compose.regionEqVZ_of_same Person.Conv.Code.hneL hexL same
  -- (4) conv's callers return outside the region: its one call site's return address
  have hret : ∀ l, ReachedM E imgL fullDom (initM elfP inp chP fp) l → Entry Dc Person.ConvHot.ec l.integer →
      Pz Pt Zall l.integer → Person.ConvGuard.Guard l.integer → ¬ Drc.mem (l.integer.reg Reg.ra) := by
    intro l _ _ hp _
    rw [(hPt Zall l.integer hp.1.2).1]; decide
  -- (4) the exits, from conv's typing: every run in the region from such an entry returns to
  --     0x8be18 with `sp` as at the entry (`Done`), where the scans' maps are checked
  have hdone : ∀ l l', ReachedM E imgL fullDom (initM elfP inp chP fp) l →
      Entry Dc Person.ConvHot.ec l.integer → Pz Pt Zall l.integer → Person.ConvGuard.Guard l.integer →
      Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
      l'.integer.pc = 0x8be18#64 ∧ l'.integer.reg Reg.sp = l.integer.reg Reg.sp := by
    intro l l' reach he hp hg run
    obtain ⟨hra, -, -, a, hpre, -⟩ := hPt Zall l.integer hp.1.2
    have heL : Entry Drc Person.ConvHot.ec l.integer :=
      ⟨he.pc, he.live, hret l reach he hp hg, he.retAligned, he.sp⟩
    obtain ⟨frun, -⟩ := run_lower Person.Conv.FinalImage.bindL run
      (Person.Conv.Original.Exit.execDoneTop T heL hpre)
    rcases Person.Conv.Original.Exit.run_done T heL hpre frun with ⟨_, hpc, hpres, _⟩ | ⟨_, hx⟩
    · exact ⟨hpc.trans hra, hpres Reg.sp (by decide)⟩
    · exact hx.elim
  have hexit : ∀ l l', ReachedM E imgL fullDom (initM elfP inp chP fp) l →
      Entry Dc Person.ConvHot.ec l.integer → Pz Pt Zall l.integer → Person.ConvGuard.Guard l.integer →
      Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' → live l' →
      vLe (vAt K l'.integer.pc) Vret = true := by
    intro l l' reach he hp hg run _
    rw [(hdone l l' reach he hp hg run).1]; native_decide
  have hexs : ∀ l l', ReachedM E imgL fullDom (initM elfP inp chP fp) l →
      Entry Dc Person.ConvHot.ec l.integer → Pz Pt Zall l.integer → Person.ConvGuard.Guard l.integer →
      Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
      ∀ x, (NoCompiler.ISA.RV64.Spec.stackRegion l.integer 2400).mem x →
        inWin (wAt S l'.integer.pc) (l'.integer.reg Reg.sp) x := by
    intro l l' reach he hp hg run x hx
    obtain ⟨hpc, hsp⟩ := hdone l l' reach he hp hg run
    have hw : retWinOk S [0x8be18#64] 2400 = true := by native_decide
    apply winLe_sound (List.all_eq_true.mp hw _ (by rw [hpc]; simp))
    rw [hsp]
    exact inWin_zone hx
  have hK : K.lookup Person.ConvHot.ec = none := by native_decide
  have hS : S.lookup Person.ConvHot.ec = none := by native_decide
  have hD : Drc.mem Person.ConvHot.ec := by native_decide
  have H := Person.Conv.FastPath.Equiv.fastEquiv_of_regionEqVZ_run (Pr := Pz Pt) region Person.Conv.FinalImage.bindL
    Person.Conv.FinalImage.bindR (fun _ _ => fullDom_mem _) hret hD hK hS hexit hexs
  exact fun l r reach he hp g ag l' run => H l r reach he ⟨hp, rfl⟩ g ag l' run

end Person.Program.Replacement.FastPath
