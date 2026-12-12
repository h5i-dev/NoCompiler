import PersonScan.DisjointNestRuleP
import PersonScan.RightPairBranch
import PersonScan.RightVisitLast
import PersonScan.RightVisitProgress
open NoCompiler.ISA.RV64

/-! The right side's visits for `disjoint_nest_of_visitsP`, with `P u := aligned (u.reg 1) 4`.
A visit consumes one output pair (`RightPair.pair_branch_from_head`) and then:
- continues with the next pixel (pc 0x10e4a4, countdown nonzero),
- exits after the last pair (pc 0x10e3b4, countdown zero, rank `N - 1`),
- or repacks the next channel pair (pc 0x10e3b4, countdown zero, rank `< N - 1`). -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast
open Person.ConvNest (c0R c1R)
open Person.Conv.FastPath.Right.OutputZoneRows (coordinateFacts gapFacts)
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)

private abbrev M := PairCellReorder.mach
private abbrev R := rightNestSpec

/-- A cut state's rank is below the total. -/
theorem right_rank_lt {w : Nat → Word} {N j : Nat} {u : State}
    (inv : R.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa w N j u) : j < N := by
  obtain ⟨ρ, cut, _, _, _, rank, total, _⟩ := inv
  have facts := cut.2.2.2.2.2.2.2.2.2.2
  have regs := cut.2.2.2.2.2.2.1
  have mem : u.mem = R.C.memL.M ρ := cut.2.2.2.2.2.2.2.2.1
  have sp : u.reg 2 = ρ.w 2 := regs (2, .var 2) (by decide +kernel)
  have countdown : u.reg 20 = ρ.w 41 - ρ.w 40 :=
    regs (20, .rop .sub (.var 41) (.var 40)) (by decide +kernel)
  let channelT : Tm := .ld .ld R.C.memL (.rop .add (.var 2) (.lit 128))
  have channelNorm : norm channelT = .var 30 := by decide +kernel
  have channel : loadVal .ld u.mem (u.reg 2 + 128#64) = ρ.w 30 := by
    rw [sp, mem]
    change channelT.W ρ = _
    rw [← norm_W ρ channelT, channelNorm]
    rfl
  have pair := facts (.br .bltu (.var 39) (.lit 128)) (by decide +kernel)
  have ch := facts (.bnot (.br .bltu (.lit 256) (.var 30))) (by decide +kernel)
  have pixel := facts (.br .bltu (.var 40) (.var 41)) (by decide +kernel)
  have dims := facts (.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))) (by decide +kernel)
  have h := facts (.bnot (.br .bltu (.lit 128) (.var 3))) (by decide +kernel)
  have w' := facts (.bnot (.br .bltu (.lit 128) (.var 4))) (by decide +kernel)
  have evenChan := facts (.br .beq (.rop .and (.var 30) (.lit 1)) (.lit 0)) (by decide +kernel)
  have lane := facts (.br .bltu (.rop .add (.rop .mul (.lit 2) (.var 39)) (.lit 1)) (.var 30))
    (by decide +kernel)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, Tm.W_rop, evalBr, evalR, BitVec.ult,
    Bool.not_eq_true', beq_iff_eq] at pair ch pixel dims h w' evenChan lane
  have area := Nat.mul_le_mul (Nat.le_of_not_gt (of_decide_eq_false h))
    (Nat.le_of_not_gt (of_decide_eq_false w'))
  have pixels : (ρ.w 41).toNat ≤ 16384 := by
    rw [dims, BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt area (by decide))]
    exact area
  have channels : (ρ.w 30).toNat ≤ 256 := Nat.le_of_not_gt (of_decide_eq_false ch)
  have even' : ρ.w 30 &&& 1#64 = 0#64 := evenChan
  obtain ⟨_, half⟩ := Person.NestArith.srlw_half (ρ.w 30) channels even'
  have hp : (ρ.w 39).toNat < 128 := of_decide_eq_true pair
  have hx : (ρ.w 40).toNat < (ρ.w 41).toNat := of_decide_eq_true pixel
  have hl := of_decide_eq_true lane
  rw [BitVec.toNat_add, BitVec.toNat_mul] at hl
  change ((2 * (ρ.w 39).toNat) % 2 ^ 64 + 1) % 2 ^ 64 < (ρ.w 30).toNat at hl
  rw [Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 39).toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at hl
  change (ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * u.reg 20).toNat = j at rank
  have simplify : ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * (ρ.w 41 - ρ.w 40) =
      ρ.w 39 * ρ.w 41 + ρ.w 40 := by bv_decide
  rw [countdown, simplify, BitVec.toNat_add, BitVec.toNat_mul] at rank
  have prod := Nat.mul_le_mul (Nat.le_of_lt hp) pixels
  rw [Nat.mod_eq_of_lt (by omega : (ρ.w 39).toNat * (ρ.w 41).toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at rank
  change (evalRW .srlw (loadVal .ld u.mem (u.reg 2 + 128#64)) 1#64 * ρ.w 41).toNat = N at total
  rw [channel, BitVec.toNat_mul] at total
  have hh : (evalRW .srlw (ρ.w 30) 1#64).toNat ≤ 128 := by omega
  have prod' := Nat.mul_le_mul hh pixels
  rw [Nat.mod_eq_of_lt (by omega)] at total
  have more : (ρ.w 39).toNat + 1 ≤ (evalRW .srlw (ρ.w 30) 1#64).toNat := by omega
  have step := Nat.mul_le_mul_right (ρ.w 41).toNat more
  rw [Nat.add_mul, Nat.one_mul] at step
  omega

/-- The pair replay from a cut state, with the branch fact. -/
theorem right_pair_branch {w : Nat → Word} {N k : Nat} {s : State}
    (inv : R.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa w N k s)
    (ra : aligned (s.reg 1) 4) (sp : aligned (s.reg 2) 16) :
    RightCellReplay.Prefix s (fun u => (RightCellReplay.PairFinished s u ∧
      RightCellReplay.Advance.Registers s u) ∧ RightPair.Branch u) := by
  obtain ⟨ρ, cut, _, _, _, _, _, _⟩ := inv
  have facts := cut.2.2.2.2.2.2.2.2.2.2
  have regs := cut.2.2.2.2.2.2.1
  have cutMem : s.mem = R.C.memL.M ρ := cut.2.2.2.2.2.2.2.2.1
  have alignSP : s.reg 2 = ρ.w 2 := regs (2, .var 2) (by decide +kernel)
  have count : loadVal .ld s.mem (s.reg 2 + 112#64) = ρ.w 42 := by
    rw [alignSP, cutMem]
    let t := Tm.ld .ld R.C.memL (.rop .add (.var 2) (.lit 112))
    change t.W ρ = ρ.w 42
    rw [← norm_W ρ t]
    have normalized : norm t = .var 42 := by decide +kernel
    rw [normalized]
    rfl
  have positive := facts (.bnot (.br .bltu (.var 42) (.lit 1))) (by decide +kernel)
  have bounded := facts (.bnot (.br .bltu (.lit 32) (.var 42))) (by decide +kernel)
  change (!decide ((ρ.w 42).toNat < 1)) = true at positive
  simp only [Bool.not_eq_true'] at positive
  change (!decide (32 < (ρ.w 42).toNat)) = true at bounded
  have fits : (ρ.w 42).toNat < 2 ^ 32 := by
    simp only [Bool.not_eq_true'] at bounded
    have hi : ¬ 32 < (ρ.w 42).toNat := of_decide_eq_false bounded
    omega
  have count' : loadVal .ld s.mem (s.reg 2 + 112#64) = BitVec.ofNat 64 (ρ.w 42).toNat := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using count
  have pos : 0 < (ρ.w 42).toNat := Nat.le_of_not_gt (of_decide_eq_false positive)
  exact @RightPair.pair_branch_from_head s _ cut.1 cut.2.2.1 ra sp pos fits count'

/-- `right_visit_preserves_buffer` with the branch fact. -/
theorem right_visit_branch {entry s : State} {N k : Nat}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (inv : R.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa (FirstCellInputs.blockWords entry) N k s)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F entry) (guard : Person.ConvGuard.Guard entry)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x)
    (ra : aligned (s.reg 1) 4) (sp : aligned (s.reg 2) 16) :
    ∃ ρ : Env, (∀ j, j < 32 → ρ.w j = FirstCellInputs.blockWords entry j) ∧
      RightCutAt ρ N k s ∧
      (2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat) ∧
      RightCellReplay.Prefix s (fun u => RightCellReplay.PairFinished s u ∧
        RightCellReplay.Advance.Registers s u ∧ RightPair.Branch u ∧
        ∀ next : Env, next.m 1 = u.mem →
          next.w 2 = ρ.w 2 → next.w 16 = ρ.w 16 →
          next.w 31 = ρ.w 31 → next.w 39 = ρ.w 39 →
          PairCellRightSegment.bufferInv.Holds 1 next) := by
  have replay : RightCellReplay.Prefix s (fun u => (RightCellReplay.PairFinished s u ∧
      RightCellReplay.Advance.Registers s u) ∧ RightPair.Branch u) := right_pair_branch inv ra sp
  obtain ⟨ρ, shared, coords, gaps, cells, depth, even, odd, memory, holds, _, _, _, _, atCut⟩ :=
    right_nest_cell inv ra sp
  have frame := RightCellFilter.frame_of_entry pre guard layout shared
  let active := {ρ with m := fun _ => s.mem}
  have concrete := right_buffer_in_actual_memory memory holds coords gaps frame cells depth
  have actualCoords : (factsPath coordinateFacts).Holds active := by
    apply factsPath_holds
    intro f member
    have pure := List.all_eq_true.mp
      (show coordinateFacts.all (Tm.pure 64) = true by decide +kernel) f member
    unfold Tm.B
    rw [← pure_eval (ρ := ρ) (ρ' := active) (fun _ _ => rfl) f pure]
    exact Person.ConvNest.fact_of coords member
  have actualGaps := OperandGapFacts.stable (a := ρ) (b := active) (fun _ _ => rfl) gaps
  have actualCells : 2384 ≤ (c0R.W active - active.w 2).toNat ∧
      2384 ≤ (c1R.W active - active.w 2).toNat := by
    simpa only [c0R, c1R, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, active] using cells
  refine ⟨ρ, shared, atCut, cells, ?_⟩
  intro n finish run
  obtain ⟨u, m, ⟨⟨visit, registers⟩, branch⟩, took, less, tail⟩ := replay run
  refine ⟨u, m, ⟨visit, registers, branch, ?_⟩, took, less, tail⟩
  intro next memAfter stack filter size pair
  exact RightCellFilter.preserve_buffer (ρ := active)
    visit even odd actualCoords actualGaps frame actualCells depth rfl memAfter stack filter size pair concrete

/-- The value-free right model: the pair visit, then a stack-only frame. -/
def rightFrameModel (w : Nat → Word) (s v : State) : Prop :=
  ∃ u, RightCellReplay.PairFinished s u ∧ ∀ x, ¬ R.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w x → v.mem x = u.mem x

/-- The repack step to the next channel pair, for `k + 1 < N`. -/
def RightNextPairStep (w : Nat → Word) (N : Nat) : Prop :=
  ∀ ρ k s u n finish, RightCutAt ρ N k s → (∀ j, j < 32 → ρ.w j = w j) →
    RightCellReplay.PairFinished s u → RightCellReplay.Advance.Registers s u →
    Core.Steps (M.step cRcF) (M.inD Drc) s u →
    Core.Run.N (M.step cRcF) (M.inD Drc) n u finish →
    u.pc = 0x10e3b4 → u.reg 20 = 0#64 → k + 1 < N →
    (2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat) →
    ∃ v m, m < n ∧ Core.Run.N (M.step cRcF) (M.inD Drc) m v finish ∧
      (R.toSideAt M NoCompiler.ISA.RV64.Rel.Lowered.isa cRcF Drc w N (rightFrameModel w)).Seg k s v ∧
      R.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa w N (k + 1) v ∧ aligned (v.reg 1) 4

/-- **visitsR** (all but the repack step, which is the hypothesis `next`). -/
theorem right_visitsP {entry : State} {N : Nat}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F entry) (guard : Person.ConvGuard.Guard entry)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x)
    (entrySP : aligned (entry.reg 2) 16)
    (next : RightNextPairStep (FirstCellInputs.blockWords entry) N) :
    VisitsP R cRcF (FirstCellInputs.blockWords entry) N
      (rightFrameModel (FirstCellInputs.blockWords entry)) (fun u => aligned (u.reg 1) 4) := by
  intro k s n finish inv ra lt run
  have sp : aligned (s.reg 2) 16 := by
    obtain ⟨ρ, cut, _, _, shared, _⟩ := inv
    have e : s.reg 2 = ρ.w 2 := cut.2.2.2.2.2.2.1 (2, .var 2) (by decide +kernel)
    rw [e, shared 2 (by decide)]
    change aligned (entry.reg 2 - 2384#64) 16
    unfold aligned at entrySP ⊢
    bv_omega
  obtain ⟨ρ, shared, atCut, cells, replay⟩ := right_visit_branch inv pre guard layout ra sp
  obtain ⟨u, m, ⟨pair, regs, branch, buffer⟩, steps, less, tail⟩ := replay run
  have segment := right_pair_segment (w := FirstCellInputs.blockWords entry) (N := N) (k := k)
    steps pair
  rcases pair.1.1 with atPixel | atBoundary
  · -- next pixel
    have nonzero : u.reg 20 ≠ 0 := fun z => by
      have := branch.mpr z
      rw [atPixel] at this
      exact absurd this (by decide)
    have packed : PairCellRightSegment.bufferInv.Holds 1 (nextPixelEnv ρ u) :=
      buffer (nextPixelEnv ρ u) rfl rfl rfl rfl rfl
    have nextInv := next_pixel_inv atCut.cut atCut.link atCut.uf shared atCut.rank atCut.count
      pair regs atPixel regs.2.2.2.1 nonzero cells packed
    refine ⟨u, m, less, tail, steps, ⟨steps, segment.2.1, u, pair, fun _ _ => rfl⟩,
      fun _ => ⟨nextInv, regs.2.2.2.2⟩, fun last => ?_⟩
    have := right_rank_lt nextInv
    omega
  · have zero : u.reg 20 = 0#64 := branch.mp atBoundary
    rcases Nat.lt_or_ge (k + 1) N with more | last
    · obtain ⟨v, m', less', tail', seg, nextInv, link⟩ :=
        next ρ k s u m finish atCut shared pair regs steps tail atBoundary zero more cells
      exact ⟨v, m', Nat.lt_trans less' less, tail', seg.1, seg, fun _ => ⟨nextInv, link⟩,
        fun e => absurd e (by omega)⟩
    · have lastRank : k + 1 = N := by omega
      obtain ⟨v, m', less', tail', seg, exit⟩ :=
        right_finish_last_visit atCut shared pair regs steps tail atBoundary zero lastRank cells
      exact ⟨v, m', Nat.lt_trans less' less, tail', seg.1, seg, fun h => absurd lastRank (by omega),
        fun _ => exit⟩

end Person.Program.Linux
