import Person.Conv.Candidate
import Person.Conv.FastPath.Equiv
import Person.Conv.FinalImage
import Person.Generated.Replay.Certificate
import Person.Conv.Compose
import Person.Conv.FastPath.Kept
import Person.Conv.FastPath.Reorder.PairCell
import Person.Conv.Guard.Spec
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # ConvPerChannel at the function level: the fast path

The original (`cLc`: ConvPerChannel at `0x8d3e8` and requant at `0x8dbf4`) against the candidate
as linked (`cRcF`: the entry jump to `0x10e000`, `nc_conv_patch` / `nc_conv_guard` /
`nc_conv_body` / `nc_pair_dot` there (`Person.ConvGuard.codeI`, the bytes of `conv_cand.o`
linked at `0x10e000`), requant at `0x8dbf4`), both run from the same entry state until they
leave the function's code `Drc`.

The LP64 observation (`abiV`): `x0`, `ra`, `sp`, `gp`, `tp`, `s0..s11` and the pc (the return
address) agree at the ends, and memory agrees outside the 2400 bytes below the entry `sp` (the
candidate's stack zone, `--stack-zone 2400`).

`fast_same` is `Person.Program.Replacement.FastPath.hfast_final`'s inner `same` for any caller (no fixed call
site, no image dead map), with the one part not proved yet, the two preludes to the loop heads,
as the hypothesis `Heads`. -/

set_option maxRecDepth 100000

namespace Person.ConvFn
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64 NoCompiler.Rel.Reorder
open NoCompiler.Machine NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ)
open Person.ConvHot (Drc ec)
open Person.Conv.FinalImage (cLc cRcF σL)

/-! ## The contract -/

/-- The registers an LP64 caller may rely on after the call: `x0`, `ra`, `sp`, `gp`, `tp`,
    `s0..s11` (`none`: the pc). -/
def abiRegs : List NoCompiler.Reg := [0, 1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def abiV : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool
  | none => true
  | some r => abiRegs.contains r

/-- The candidate's stack bound: it may use the 2400 bytes below the entry `sp`. -/
abbrev stackZone : Nat := 2400

/-- **What the caller observes**: the ends agree on the LP64 registers and the pc, and on every
    memory byte outside the stack zone `[sp - 2400, sp)` of the entry state `s`. -/
def Obs (s l' r' : State) : Prop :=
  MAgree abiV (fun _ => true) (fun x => (NoCompiler.ISA.RV64.Spec.stackRegion s stackZone).mem x)
    (NoCompiler.ISA.RV64.Lowering.view l') (NoCompiler.ISA.RV64.Lowering.view r')

/-- **The fast path's entry contract** (the guard true): the LP64 entry (`Entry`: pc, live, `ra`
    outside the function and 4-aligned, `sp` 16-aligned), the call layout the guard reads
    (`Hyp`: the parameter and shape structs above the patch's 112-byte frame), `sp` high enough
    (`SpHigh`), the per-channel shifts in `[-31, 31]` (`ShiftData`), and the original's typed
    precondition `σL` (`conv/typed/conv_orig_rq.typed.s`: the buffers the shapes describe, which the
    original may read and the output it may write), whose buffers lie outside the candidate's
    stack frame (2384 bytes below `sp`). -/
def FastPre (T : Typed.TokEnv) (s : State) : Prop :=
  Entry Drc ec s ∧ Person.ConvGuard.Hyp s ∧ Person.ConvGuard.Guard s ∧ Person.ConvGuard.SpHigh s ∧
    Person.ConvGuard.ShiftData s.mem (Rel.regN s 12) (Person.ConvGuard.OD s) ∧
    ∃ a, (σL.spec T).pre a s ∧
      (∀ c ∈ σL.entryCaps, ∀ x, c.fp a.1 a.2 x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x) ∧
      2384 ≤ (s.reg Reg.sp).toNat ∧ (s.reg Reg.sp).toNat ≤ 2 ^ 60

abbrev R : ReorderCert := Person.Generated.Replay.Certificate.replayCert.R
abbrev uq := Person.RqContract.u

/-- **The preludes** (open): from an entry satisfying the fast contract, both runs pass their
    loop heads at rank 0 with one block valuation `w0`, memories equal outside the zone, the
    kept words, and the shift range (`Person.Program.Replacement.FastPath`'s `heads`). -/
def Heads (T : Typed.TokEnv) : Prop :=
  ∀ s, FastPre T s → ∀ s' r', Core.Run (stepOf cLc) (inDom Drc) s s' →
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
        (-31 : Int) ≤ shift.toInt ∧ shift.toInt ≤ 31)

theorem agz_refl (s : State) : AgZ (fun _ => False) s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem abi_keep : ∀ q : NoCompiler.Reg, abiV (some q) = true →
    q ∈ Person.ConvReorder.keepE ∨ q = 0 ∨ q = 3 ∨ q = 4 := by decide

open NoCompiler.Rel.Gen (FinalFrom) in
/-- The returns' agreement (`FinalFrom` over `keepE`, the 2400 bytes below `sp` excluded, `gp`/`tp`
    unwritten on both sides) is the LP64 observation. -/
theorem obs_of_final {s l' r' : State}
    (hL : l'.regs 0 = s.regs 0 ∧ l'.trace = s.trace) (hR : r'.regs 0 = s.regs 0 ∧ r'.trace = s.trace)
    (hgt : ∀ q : NoCompiler.Reg, q = 3 ∨ q = 4 → l'.reg q = s.reg q ∧ r'.reg q = s.reg q)
    (hf : FinalFrom (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) Person.ConvReorder.keepE NoCompiler.ISA.RV64.Rel.Lowered.isa [] 2400 s l' r' s.mem) :
    Obs s l' r' := by
  obtain ⟨pc, liveL, liveR, regs, mem, -, -⟩ := hf
  refine ⟨fun r hr => ?_, fun _ _ => rfl, fun x hx => ?_, pc, ?_⟩
  · cases r with
    | none => rfl
    | some q =>
      rcases abi_keep q hr with hk | h0 | hg
      · have e := regs q (by simpa using hk)
        simpa [NoCompiler.ISA.RV64.Rel.Lowered.mach, Rel.regN, NoCompiler.ISA.RV64.Lowering.view] using e
      · subst h0; simp [NoCompiler.ISA.RV64.Lowering.view, NoCompiler.ISA.RV64.State.reg]
      · have e := hgt q hg
        show l'.reg q = r'.reg q
        rw [e.1, e.2]
  · refine mem x (fun hz => hx ?_) rfl
    have e : NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.sp = s.reg Reg.sp := by
      simp [NoCompiler.ISA.RV64.Rel.Lowered.mach, Rel.regN, NoCompiler.ISA.RV64.Rel.Lowered.isa]
    rw [e] at hz; exact hz
  · show (l'.regs 0, l'.trace, l'.exit) = (r'.regs 0, r'.trace, r'.exit)
    rw [hL.1, hL.2, hR.1, hR.2, show l'.exit = none from liveL, show r'.exit = none from liveR]

/-- **ConvPerChannel's fast path at the function level.** From an entry satisfying the fast
    contract, every finished run of the original is matched by a
    finished run of the candidate from the same state, the ends agreeing as the caller observes
    (`Obs`). The preludes (`Heads`) are the hypothesis. (The original terminates by its typing,
    `Person.Conv.Original.Exit.execDone`.) -/
theorem fast_same (T : Typed.TokEnv) (heads : Heads T) :
    ∀ s, FastPre T s → ∀ s', Core.Run (stepOf cLc) (inDom Drc) s s' →
      ∃ r', Core.Run (stepOf cRcF) (inDom Drc) s r' ∧ Obs s s' r' := by
  intro s pre s' run
  obtain ⟨he, hh, hg, hhigh, hsd, ⟨ι, F⟩, hpre, hlay, hlo, hhi⟩ := pre
  have hexR : Core.Exec (stepOf cRcF) (inDom Drc) (fun _ => True) s :=
    Person.Conv.Candidate.exitR T he hh hg (Z := fun _ => False) (fun _ h => h.elim) (agz_refl s)
      hhigh hpre (fun _ _ _ _ h => h) hlay hlo hhi
  have epiChecked : Person.ConvReorder.epiCheckFor cRcF = true := by native_decide
  have noSysR : ∀ u, inDom Drc u → cRcF.instr u.pc ≠ some .ecall :=
    noEcallDom_sound (by native_decide)
  obtain ⟨r', runR, _⟩ := Core.Exec.run hexR
  obtain ⟨w0, NL, NR, u0, v0, wb, su, sv, tailL, tailR, nL, nR, invL, invR, agree, savedL, savedR, shifts⟩ :=
    heads s ⟨he, hh, hg, hhigh, hsd, (ι, F), hpre, hlay, hlo, hhi⟩ s' r' run runR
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
  have retOutside : ¬ NoCompiler.ISA.RV64.Rel.Lowered.mach.inDom Drc (NoCompiler.ISA.RV64.Rel.Lowered.mach.retPc (NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.ra)) := by
    change ¬ Drc.mem (s.reg Reg.ra)
    exact he.ret
  have retAligned : NoCompiler.ISA.RV64.Rel.Lowered.mach.retOk (NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) := by
    change aligned (s.reg Reg.ra) 4
    exact he.retAligned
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
  exact ⟨r', runR, obs_of_final ⟨c.1.trans a.1, c.2.trans a.2⟩ ⟨d.1.trans b.1, d.2.trans b.2⟩ gt final⟩

#print axioms fast_same

end Person.ConvFn
