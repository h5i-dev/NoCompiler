import PersonScan.RightNestRank
open NoCompiler.ISA.RV64

/-! Instantiate the existing reorder rule with the nonoverlapping cuts.
The visit geometry checks are discharged here. The recurrent execution
and matching cell values are separate proof obligations. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast
open Person.Conv.FinalImage (cLc cRcF)
open Person.ConvHot (Drc)

private abbrev M := PairCellReorder.mach
private abbrev L := DisjointLeftVisit.spec
private abbrev R := rightNestSpec
private abbrev C := PairCellReorder.originalCert

/-- A segment checker or a linked replay can establish this contract.
It includes the next cut and its buffer invariants at every rank. -/
def Visits (S : Spec) (code : Code) (w : Nat → Word) (N : Nat)
    (model : State → State → Prop) : Prop :=
  let side := S.toSideAt M NoCompiler.ISA.RV64.Rel.Lowered.isa code Drc w N model
  ∀ k u n sf, side.Inv k u → k < N → Core.Run.N side.step side.inD n u sf →
    ∃ u' m, m < n ∧ Core.Run.N side.step side.inD m u' sf ∧
      Core.Steps side.step side.inD u u' ∧ side.Seg k u u' ∧
      (k + 1 < N → side.Inv (k + 1) u') ∧ (k + 1 = N → side.Exit u')

theorem disjoint_nest_of_visits {w : Nat → Word} {NL NR : Nat}
    {leftModel rightModel : State → State → Prop} {l r finishL finishR : State}
    (nL : 0 < NL) (nR : 0 < NR)
    (startL : L.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa w NL 0 l)
    (startR : R.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa w NR 0 r)
    (visitsL : Visits L cLc w NL leftModel)
    (visitsR : Visits R cRcF w NR rightModel)
    (runL : Core.Run (M.step cLc) (M.inD Drc) l finishL)
    (runR : Core.Run (M.step cRcF) (M.inD Drc) r finishR)
    (agree : ∀ x, ¬ L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w x → l.mem x = r.mem x)
    (cell : let a := L.toSideAt M NoCompiler.ISA.RV64.Rel.Lowered.isa cLc Drc w NL leftModel
            let b := R.toSideAt M NoCompiler.ISA.RV64.Rel.Lowered.isa cRcF Drc w NR rightModel
      ∀ i j u u' v v' x, a.Inv i u → b.Inv j v → a.Seg i u u' → b.Seg j v v' →
        x ∈ a.addrs u → x ∈ b.addrs v →
        (∀ y, ¬ (y - C.out.W (env0 w)).toNat < (C.len.W (env0 w)).toNat →
          ¬ L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w y → u.mem y = v.mem y) →
        u.mem x = v.mem x → u'.mem x = v'.mem x) :
    ∃ u v, L.Exit M NoCompiler.ISA.RV64.Rel.Lowered.isa w u ∧ R.Exit M NoCompiler.ISA.RV64.Rel.Lowered.isa w v ∧
      Core.Steps (M.step cLc) (M.inD Drc) l u ∧ Core.Steps (M.step cRcF) (M.inD Drc) r v ∧
      (∀ x, ¬ L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w x → u.mem x = v.mem x) ∧
      Core.Run (M.step cLc) (M.inD Drc) u finishL ∧ Core.Run (M.step cRcF) (M.inD Drc) v finishR := by
  have okL := spec_ok_at (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) DisjointLeftVisit.dec_sound
    (by decide +kernel) DisjointLeftVisit.visit_checked w NL startL visitsL
  have okR := spec_ok_at (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) DisjointVisit.dec_sound
    (by decide +kernel) right_nest_visit w NR startR visitsR
  have zone : R.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w = L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w := rfl
  rw [zone] at okR
  obtain ⟨_, countedL⟩ := runL.toN
  obtain ⟨_, countedR⟩ := runR.toN
  obtain ⟨u, v, exitL, exitR, tookL, tookR, same, ⟨_, _, tailL⟩, ⟨_, _, tailR⟩, _, _⟩ :=
    reorder_sound _ _ okL okR nL nR startL startR countedL countedR agree cell
  exact ⟨u, v, exitL, exitR, tookL, tookR, same, Core.Run.ofN tailL, Core.Run.ofN tailR⟩


/-- The checked right replay already supplies the concrete segment's
write frame. The segment exposes both output addresses used by the
nonoverlapping reorder cut. -/
theorem right_pair_segment {w : Nat → Word} {N k : Nat} {s u : State}
    (steps : Core.Steps (M.step cRcF) (M.inD Drc) s u)
    (pair : RightCellReplay.PairFinished s u) :
    (R.toSideAt M NoCompiler.ISA.RV64.Rel.Lowered.isa cRcF Drc w N RightCellReplay.PairFinished).Seg k s u := by
  refine ⟨steps, ?_, pair⟩
  intro a outside _
  have addrs : R.addrs M s = [s.reg 23 - 1#64, s.reg 23] := by
    change [s.reg 23 + 0xffffffffffffffff#64 * 1#64, s.reg 23] = _
    have prev : s.reg 23 + 0xffffffffffffffff#64 * 1#64 = s.reg 23 - 1#64 := by bv_omega
    rw [prev]
  rw [addrs] at outside
  exact pair.2 a (fun h => outside (by simp [h])) (fun h => outside (by simp [h]))

/-- Consume one checked right output pair, retaining the counted tail,
the segment write frame, and the rank in the current pair coordinates. -/
theorem right_pair_visit {entry s finish : State} {N k n : Nat}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (inv : R.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa (FirstCellInputs.blockWords entry) N k s)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F entry)
    (guard : Person.ConvGuard.Guard entry)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x)
    (ra : aligned (s.reg 1) 4) (sp : aligned (s.reg 2) 16)
    (run : Core.Run.N (M.step cRcF) (M.inD Drc) n s finish) :
    ∃ u m, m < n ∧ Core.Run.N (M.step cRcF) (M.inD Drc) m u finish ∧
      (R.toSideAt M NoCompiler.ISA.RV64.Rel.Lowered.isa cRcF Drc (FirstCellInputs.blockWords entry) N
        RightCellReplay.PairFinished).Seg k s u ∧
      RightCellReplay.Advance.Registers s u ∧
      (∃ rankEnv : Env, (∀ j, j < 32 → rankEnv.w j = FirstCellInputs.blockWords entry j) ∧
        (R.rank.eval (Rel.regN u) u.mem rankEnv.w).toNat = k + 1) ∧
      ∃ ρ : Env, (∀ j, j < 32 → ρ.w j = FirstCellInputs.blockWords entry j) ∧
        ∀ next : Env, next.m 1 = u.mem →
          next.w 2 = ρ.w 2 → next.w 16 = ρ.w 16 →
          next.w 31 = ρ.w 31 → next.w 39 = ρ.w 39 →
          PairCellRightSegment.bufferInv.Holds 1 next := by
  obtain ⟨ρ, shared, _, _, replayVisit⟩ := right_visit_preserves_buffer inv pre guard layout ra sp
  obtain ⟨u, m, ⟨pair, registers, buffer⟩, steps, less, tail⟩ := replayVisit run
  exact ⟨u, m, less, tail, right_pair_segment steps pair, registers, right_same_pair_rank inv pair,
    ρ, shared, buffer⟩

end Person.Program.Linux
