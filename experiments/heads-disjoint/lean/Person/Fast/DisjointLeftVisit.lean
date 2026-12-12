import Person.Conv.FastPath.Prelude.FirstCellLayout
import Person.Conv.FastPath.Reorder.PairCell
import Person.Fast.OperandGapFacts
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! The original visit's range check depends on its coordinates and the
same modular output/stack gaps as the candidate visit. -/
namespace Person.Fast.DisjointLeftVisit
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.ConvNest
open FirstCellLayout (orderedOutput strictOutputEnd outputNoWrap)
open OutputZoneRows (gapFacts)

def spSmall : Tm := .br .bltu (.var 2) (.lit 0x1000000000000000)

def valueFacts : List Tm :=
  let prior := PairCellReorder.originalCert.left.C.facts
  prior.take 13 ++ (prior.drop 19).take 10 ++ [spSmall]

private def plus (base : Tm) (offset : Nat) : Tm :=
  .rop .add base (.lit (BitVec.ofNat 64 offset))

def descriptorFact (base : Nat) : Tm :=
  let start := Tm.var base
  let last := plus start 23
  andT [.bnot (.br .bltu last start),
    orT (.br .bltu last (PairCellFrame.slot 2032))
      (.bnot (.br .bltu start (PairCellFrame.slot 2384)))]

def descriptorOutputFact (base : Nat) : Tm :=
  andT [NLemma.leT (.lit 24) (.rop .sub oT (.var base)),
    NLemma.leT lT (.rop .sub (.var base) oT)]

theorem descriptorOutputFact_of_gaps {ρ : Env} {base : Nat}
    (before : 24 ≤ (oT.W ρ - ρ.w base).toNat)
    (after : (lT.W ρ).toNat ≤ (ρ.w base - oT.W ρ).toNat) :
    (descriptorOutputFact base).B ρ = true := by
  simp only [descriptorOutputFact, andT, Tm.B_bnot, orT_B,
    Bool.not_or, Bool.not_not, Bool.and_eq_true, Bool.not_eq_true']
  rw [NLemma.leT_B, NLemma.leT_B]
  exact ⟨decide_eq_true before, decide_eq_true after⟩

def descriptorFacts : List Tm :=
  [36, 37, 38].flatMap fun base => [descriptorFact base, descriptorOutputFact base]

theorem descriptorFact_of_separation {ρ : Env} {base : Nat}
    (stack : (ρ.w 2).toNat < 2 ^ 60)
    (space : (ρ.w base).toNat + 24 ≤ 2 ^ 64)
    (separated : (ρ.w base).toNat + 24 ≤ (ρ.w 2).toNat + 2032 ∨
      (ρ.w 2).toNat + 2384 ≤ (ρ.w base).toNat) :
    (descriptorFact base).B ρ = true := by
  simp only [descriptorFact, plus, andT, orT_B, Tm.B_bnot, Tm.B_br, evalBr,
    PairCellFrame.slot, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR,
    Bool.not_or, Bool.not_not, Bool.and_eq_true, Bool.not_eq_true']
  simp only [BitVec.ult, BitVec.toNat_add, show (23#64 : Word).toNat = 23 by rfl,
    show (2032#64 : Word).toNat = 2032 by rfl, show (2384#64 : Word).toNat = 2384 by rfl]
  rw [Nat.mod_eq_of_lt (by omega : (ρ.w base).toNat + 23 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (ρ.w 2).toNat + 2032 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (ρ.w 2).toNat + 2384 < 2 ^ 64)]
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem descriptor_slot {ρ : Env} {base field off : Nat}
    (stack : (ρ.w 2).toNat < 2 ^ 60) (shape : (descriptorFact base).B ρ = true)
    (fieldFits : field + 4 ≤ 24) (lo : 2032 ≤ off) (hi : off + 8 ≤ 2384) :
    (disjT (plus (.var base) field) (PairCellFrame.slot off) 4 8).B ρ = true := by
  let a := ρ.w base
  let sp := ρ.w 2
  have spBound : sp.toNat < 2 ^ 60 := stack
  change (descriptorFact base).B ρ = true at shape
  simp only [descriptorFact, plus, andT, orT_B, Tm.B_bnot, Tm.B_br, evalBr,
    PairCellFrame.slot, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, Bool.not_or, Bool.not_not,
    Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    BitVec.ult] at shape
  have last : ¬ (a + 23#64).toNat < a.toNat := of_decide_eq_false shape.1
  have sides : (a + 23#64).toNat < (sp + 2032#64).toNat ∨
      ¬ a.toNat < (sp + 2384#64).toNat :=
    shape.2.imp of_decide_eq_true of_decide_eq_false
  have aLimit : a.toNat + 23 < 2 ^ 64 := by bv_omega
  have ordered : a.toNat + 23 < sp.toNat + 2032 ∨ sp.toNat + 2384 ≤ a.toNat := by
    simp only [BitVec.toNat_add] at sides
    change (a.toNat + 23) % 2 ^ 64 < (sp.toNat + 2032) % 2 ^ 64 ∨
      ¬ a.toNat < (sp.toNat + 2384) % 2 ^ 64 at sides
    rw [Nat.mod_eq_of_lt aLimit, Nat.mod_eq_of_lt (by omega : sp.toNat + 2032 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp.toNat + 2384 < 2 ^ 64)] at sides
    exact sides.imp id Nat.le_of_not_gt
  let x := a + BitVec.ofNat 64 field
  let y := sp + BitVec.ofNat 64 off
  have xNat : x.toNat = a.toNat + field := by
    simp only [x, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : field < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have yNat : y.toNat = sp.toNat + off := by
    simp only [y, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit, Bool.or_false,
    Bool.or_eq_true, andT, Tm.B_bnot, Bool.not_or, Bool.not_not, Bool.and_eq_true, Tm.B_br,
    evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true']
  change ((y + 8#64).ult y = false ∧ x.ult (y + 8#64) = false ∧ (x + 3#64).ult x = false) ∨
    ((x + 4#64).ult x = false ∧ y.ult (x + 4#64) = false ∧ (y + 7#64).ult y = false)
  simp only [BitVec.ult, BitVec.toNat_add, show (8#64 : Word).toNat = 8 by rfl,
    show (7#64 : Word).toNat = 7 by rfl, show (4#64 : Word).toNat = 4 by rfl,
    show (3#64 : Word).toNat = 3 by rfl, xNat, yNat, decide_eq_false_iff_not]
  rw [Nat.mod_eq_of_lt (by omega : sp.toNat + off + 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : sp.toNat + off + 7 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.toNat + field + 3 < 2 ^ 64)]
  rcases ordered with below | above
  · right
    rw [Nat.mod_eq_of_lt (by omega : a.toNat + field + 4 < 2 ^ 64)]
    omega
  · left
    omega

def descriptorLoadRows : TabN :=
  [36, 37, 38].flatMap fun base =>
    [4, 8, 12, 16].flatMap fun field =>
      (List.range 44).map fun i =>
        (factsPath [spSmall, descriptorFact base],
          norm (disjT (plus (.var base) field) (PairCellFrame.slot (2032 + i * 8)) 4 8), true)

theorem descriptorLoadRows_ok : TabNOk descriptorLoadRows := by
  intro row member ρ hp
  obtain ⟨base, _, hb⟩ := List.mem_flatMap.mp member
  obtain ⟨field, hf, hfield⟩ := List.mem_flatMap.mp hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hfield
  have stack := fact_of hp (List.mem_cons_self ..)
  have shape := fact_of hp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have low : (ρ.w 2).toNat < 2 ^ 60 := BitVec.lt_def.mp (lt_of_fact stack)
  have fit : field + 4 ≤ 24 := by simp at hf; rcases hf with rfl | rfl | rfl | rfl <;> decide
  have slot := List.mem_range.mp hi
  rw [norm_B]
  exact descriptor_slot low shape fit (by omega) (by omega)

def spec : Spec :=
  let baseline := PairCellReorder.originalCert.left
  { baseline with C := { baseline.C with facts :=
      valueFacts ++ (outputNoWrap :: gapFacts) ++ OperandGapFacts.facts ++ descriptorFacts } }

private def cell : Tm :=
  .rop .add (.rop .add oT (.rop .mul (.rop .add (.rop .mul (.rop .add
    (.rop .mul (.var 32) (.var 3)) (.var 33)) (.var 4)) (.var 34)) (.var 30))) (.var 35)

private theorem cellW {ρ : Env} : cell.W ρ = oT.W ρ + rAL.W ρ := by
  rw [cell, rAL_eq]
  simp only [Tm.W_rop, evalR, BitVec.add_assoc]

private theorem shiftedCellW {ρ : Env} : (Tm.shift limT cell).W ρ =
    oT.W ρ + (Tm.shift limT rAL).W ρ := by
  rw [cell, rAL_eq]
  simp only [Tm.shift, zL.2.2.2, Tm.W_rop, evalR, BitVec.add_assoc]
  rfl

private def coordinates : List Tm :=
  [.br .beq (.var 32) (.lit 0), .br .bltu (.var 33) (.var 3),
    .br .bltu (.var 34) (.var 4), .br .bltu (.var 35) (.var 30),
    .bnot (.br .bltu (.lit 128) (.var 3)), .bnot (.br .bltu (.lit 128) (.var 4)),
    .bnot (.br .bltu (.lit 256) (.var 30))]

private theorem within_output {ρ : Env} (p : (factsPath coordinates).Holds ρ) :
    (cell.W ρ - oT.W ρ).toNat < (lT.W ρ).toNat := by
  have a0 := fact_of p (show .br .beq (.var 32) (.lit 0) ∈ coordinates by decide)
  have a1 := fact_of p (show .br .bltu (.var 33) (.var 3) ∈ coordinates by decide)
  have a2 := fact_of p (show .br .bltu (.var 34) (.var 4) ∈ coordinates by decide)
  have a3 := fact_of p (show .br .bltu (.var 35) (.var 30) ∈ coordinates by decide)
  have a4 := fact_of p (show .bnot (.br .bltu (.lit 128) (.var 3)) ∈ coordinates by decide)
  have a5 := fact_of p (show .bnot (.br .bltu (.lit 128) (.var 4)) ∈ coordinates by decide)
  have a6 := fact_of p (show .bnot (.br .bltu (.lit 256) (.var 30)) ∈ coordinates by decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, evalBr, BitVec.ult,
    beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at a0 a1 a2 a3 a4 a5 a6
  rw [cell, oT_eq, lT_eq]
  simp only [Tm.W_rop, Tm.W_var, evalR]
  exact (Person.NestArith.cellL _ _ _ _ _ _ _ _ a0 (BitVec.lt_def.mpr (of_decide_eq_true a1))
    (BitVec.lt_def.mpr (of_decide_eq_true a2)) (BitVec.lt_def.mpr (of_decide_eq_true a3)) (BitVec.le_def.mpr (by exact Nat.le_of_not_gt (of_decide_eq_false a4)))
    (BitVec.le_def.mpr (by exact Nat.le_of_not_gt (of_decide_eq_false a5)))
    (BitVec.le_def.mpr (by exact Nat.le_of_not_gt (of_decide_eq_false a6)))).1

private def stackQuery : Tm := norm (NLemma.leT (.lit 2384) (.rop .sub cell (.var 2)))
private def rankNe : Path := [(eqT rAL (Tm.shift limT rAL), false)]

def rows : List (Path × Tm × Bool) :=
  [(factsPath coordinates, norm (NLemma.ltT (.rop .sub cell oT) lT), true),
    (factsPath coordinates ++ factsPath gapFacts, stackQuery, true),
    ([], norm (eqT (.rop .mul (SL.sT Person.Conv.FastPath.Reorder.LevelDecision.decV SL.N) (.lit 1)) lT), true),
    (rankNe, norm (eqT cell (Tm.shift limT cell)), false)]

theorem rows_ok : TabOk rows := by
  intro e he ρ hp
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · rw [norm_B, NLemma.ltT_B]
    exact decide_eq_true (within_output hp)
  · have inOut := within_output (fun e h => hp e (List.mem_append_left _ h))
    have start := fact_of (fun e h => hp e (List.mem_append_right _ h))
      (show NLemma.leT (.lit 2384) (.rop .sub oT (.var 2)) ∈ gapFacts by decide)
    have finish := fact_of (fun e h => hp e (List.mem_append_right _ h))
      (show NLemma.leT lT (.rop .sub (.var 2) oT) ∈ gapFacts by decide)
    rw [NLemma.leT_B, Tm.W_lit, Tm.W_rop, Tm.W_var, evalR] at start
    rw [NLemma.leT_B, Tm.W_rop, Tm.W_var, evalR] at finish
    rw [stackQuery, norm_B, NLemma.leT_B, Tm.W_lit, Tm.W_rop, Tm.W_var, evalR]
    exact decide_eq_true (OutputGaps.outside_of_gap (of_decide_eq_true start)
      (of_decide_eq_true finish) inOut)
  · rw [norm_B, eqT_B, NL_eq, lT_eq]
    rw [beq_iff_eq]
    change (_ : Word) * 1#64 = _
    exact BitVec.mul_one _
  · have h := hp _ (List.mem_singleton.mpr rfl)
    simp only [eqT_B, beq_eq_false_iff_ne] at h
    rw [norm_B, eqT_B, beq_eq_false_iff_ne]
    intro e
    apply h
    rw [cellW, shiftedCellW] at e
    bv_omega

def dec := decTabSub rows Person.Conv.FastPath.Reorder.LevelDecision.decV

theorem dec_sound : DecSound dec := decTabSub_sound rows_ok Person.Conv.FastPath.Reorder.LevelDecision.decV_sound

theorem visit_checked :
    spec.visitOk NoCompiler.ISA.RV64.Rel.Lowered.isa dec PairCellReorder.originalCert.out
      PairCellReorder.originalCert.len PairCellReorder.originalCert.lim = true := by
  decide +kernel

private def framePath := factsPath coordinates ++ factsPath gapFacts ++ factsPath [spSmall]

/-- The checked query used by the left cell when resolving a saved
stack slot across its output store. -/
theorem stack_slot_disjoint {ρ : Env} (path : framePath.Holds ρ) {off width : Nat}
    (positive : 0 < width) (fits : off + width ≤ 2384) :
    (disjT cell (Person.Conv.FastPath.PairCell.Frame.slot off) 1 width).B ρ = true := by
  have fromHead : (factsPath coordinates ++ factsPath gapFacts).Holds ρ :=
    fun e he => path e (List.mem_append_left _ he)
  have inOut := within_output (fun e h => fromHead e (List.mem_append_left _ h))
  have start := fact_of (fun e h => fromHead e (List.mem_append_right _ h))
    (show NLemma.leT (.lit 2384) (.rop .sub oT (.var 2)) ∈ gapFacts by decide)
  have finish := fact_of (fun e h => fromHead e (List.mem_append_right _ h))
    (show NLemma.leT lT (.rop .sub (.var 2) oT) ∈ gapFacts by decide)
  rw [NLemma.leT_B, Tm.W_lit, Tm.W_rop, Tm.W_var, evalR] at start
  rw [NLemma.leT_B, Tm.W_rop, Tm.W_var, evalR] at finish
  have outside := OutputGaps.outside_of_gap (of_decide_eq_true start) (of_decide_eq_true finish) inOut
  have small := fact_of (fs := [spSmall]) (fun e h => path e (List.mem_append_right _ h))
    (List.mem_singleton.mpr rfl)
  simp only [spSmall, Tm.B_br, Tm.W_lit, Tm.W_var, evalBr, BitVec.ult] at small
  have spBound : (ρ.w 2).toNat < 2 ^ 60 := of_decide_eq_true small
  let a := cell.W ρ
  let b := (Person.Conv.FastPath.PairCell.Frame.slot off).W ρ
  have bNat : b.toNat = (ρ.w 2).toNat + off := by
    simp only [b, Person.Conv.FastPath.PairCell.Frame.slot, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : off < 2^64), Nat.mod_eq_of_lt (by omega)]
  have endNat : (b + BitVec.ofNat 64 width).toNat = b.toNat + width := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : width < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have lastNat : (b + BitVec.ofNat 64 (width - 1)).toNat = b.toNat + (width - 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : width - 1 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit, Bool.or_false,
    Bool.or_eq_true, andT, Tm.B_bnot, Bool.not_or, Bool.not_not, Bool.and_eq_true,
    Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true']
  change ((b + BitVec.ofNat 64 width).ult b = false ∧
      a.ult (b + BitVec.ofNat 64 width) = false ∧ (a + 0#64).ult a = false) ∨
    ((a + 1#64).ult a = false ∧ b.ult (a + 1#64) = false ∧
      (b + BitVec.ofNat 64 (width - 1)).ult b = false)
  by_cases lower : a.toNat < (ρ.w 2).toNat
  · right
    have nextNat : (a + 1#64).toNat = a.toNat + 1 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change a.toNat + 1 < 2 ^ 64; omega)
    simp only [BitVec.ult, nextNat, lastNat, decide_eq_false_iff_not]
    omega
  · left
    change 2384 ≤ (a - ρ.w 2).toNat at outside
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_gt lower))] at outside
    simp only [BitVec.ult, endNat, BitVec.add_zero, decide_eq_false_iff_not]
    omega

def frameRows : List (Path × Tm × Bool) :=
  (List.range 30).map fun i =>
    (framePath, norm (disjT cell (Person.Conv.FastPath.PairCell.Frame.slot (2040 + 8 * i)) 1 8), true)

theorem frameRows_ok : TabOk frameRows := by
  intro row member ρ hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp hi
  rw [norm_B]
  exact stack_slot_disjoint hp (by decide) (by omega)


/-- Load resolution asks with the saved slot first and the cell store
second. Both orientations express the same two address comparisons. -/
def loadFrameRows : TabN :=
  (List.range 30).map fun i =>
    (framePath, norm (disjT (PairCellFrame.slot (2040 + 8 * i)) cell 8 1), true)

theorem loadFrameRows_ok : TabNOk loadFrameRows := by
  intro row member ρ hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp hi
  have symm (a b : Tm) (aw bw : Nat) :
      (disjT a b aw bw).B ρ = (disjT b a bw aw).B ρ := by
    simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B,
      Tm.B_blit, Bool.or_false]
    exact Bool.or_comm _ _
  rw [norm_B, symm]
  exact stack_slot_disjoint hp (by decide) (by omega)


private theorem descriptor_output_cell {ρ : Env} {base field : Nat}
    (coords : (factsPath coordinates).Holds ρ)
    (shape : (descriptorFact base).B ρ = true)
    (gap : (descriptorOutputFact base).B ρ = true) (fits : field + 4 < 24) :
    (disjT (plus (.var base) field) cell 4 1).B ρ = true := by
  simp only [descriptorOutputFact, andT, Tm.B_bnot, orT_B, Bool.not_or, Bool.not_not,
    Bool.and_eq_true] at gap
  rw [NLemma.leT_B, NLemma.leT_B] at gap
  have before : 24 ≤ (oT.W ρ - ρ.w base).toNat := of_decide_eq_true gap.1
  have after : (lT.W ρ).toNat ≤ (ρ.w base - oT.W ρ).toNat := of_decide_eq_true gap.2
  have outside := OutputGaps.outside_of_region_gaps before after (within_output coords)
  let a := ρ.w base
  let b := cell.W ρ
  let x := a + BitVec.ofNat 64 field
  simp only [descriptorFact, plus, andT, orT_B, Tm.B_bnot, Tm.B_br, evalBr,
    PairCellFrame.slot, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, Bool.not_or, Bool.not_not,
    Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', BitVec.ult] at shape
  have noLast : ¬ (a + 23#64).toNat < a.toNat := of_decide_eq_false shape.1
  have limit : a.toNat + 23 < 2 ^ 64 := by bv_omega
  have xNat : x.toNat = a.toNat + field := by
    simp only [x, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : field < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit,
    Bool.or_false, Bool.or_eq_true, andT, Tm.B_bnot, Bool.not_or, Bool.not_not,
    Bool.and_eq_true, Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true']
  change ((b + 1#64).ult b = false ∧ x.ult (b + 1#64) = false ∧ (x + 3#64).ult x = false) ∨
    ((x + 4#64).ult x = false ∧ b.ult (x + 4#64) = false ∧ (b + 0#64).ult b = false)
  simp only [BitVec.add_zero, BitVec.ult, BitVec.toNat_add, xNat,
    show (1#64 : Word).toNat = 1 by rfl, show (3#64 : Word).toNat = 3 by rfl,
    show (4#64 : Word).toNat = 4 by rfl, decide_eq_false_iff_not]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat + field + 3 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.toNat + field + 4 < 2 ^ 64)]
  by_cases below : b.toNat < a.toNat
  · left
    rw [Nat.mod_eq_of_lt (by have := a.isLt; omega : b.toNat + 1 < 2 ^ 64)]
    omega
  · right
    change 24 ≤ (b - a).toNat at outside
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))] at outside
    omega

private def shapeFacts : List Tm :=
  [8, 12, 16].zip [3, 4, 30] |>.map fun (offset, reg) =>
    .br .beq (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit offset))) (.var reg)

private theorem raw_output_cell {ρ : Env} (path : (framePath ++ factsPath shapeFacts).Holds ρ) :
    PairCellFrame.rawOut.W ρ = cell.W ρ := by
  have co (f : Tm) (member : f ∈ coordinates) : f.B ρ = true :=
    fact_of (fun e h => path e (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ h)))) member
  have shapes (f : Tm) (member : f ∈ shapeFacts) : f.B ρ = true :=
    fact_of (fun e h => path e (List.mem_append_right _ h)) member
  have same : PairCellFrame.outCell.W ρ = cell.W ρ := by
    rw [cellW]
    simp only [PairCellFrame.outCell, csL_eq, List.headD, rAL_eq, oT_eq, Tm.W_rop, evalR, BitVec.add_assoc]
  rw [← same]
  exact PairCellFrame.rawOut_eq_of_coordinates
    (eq_of_fact (co (.br .beq (.var 32) (.lit 0)) (by decide)))
    (lt_of_fact (co (.br .bltu (.var 33) (.var 3)) (by decide)))
    (lt_of_fact (co (.br .bltu (.var 34) (.var 4)) (by decide)))
    (lt_of_fact (co (.br .bltu (.var 35) (.var 30)) (by decide)))
    (le_of_fact (co (.bnot (.br .bltu (.lit 128) (.var 3))) (by decide)))
    (le_of_fact (co (.bnot (.br .bltu (.lit 128) (.var 4))) (by decide)))
    (le_of_fact (co (.bnot (.br .bltu (.lit 256) (.var 30))) (by decide)))
    (eq_of_fact (shapes (.br .beq (.ld .lw (.mvar 1) (plus (.var 38) 8)) (.var 3)) (by decide)))
    (eq_of_fact (shapes (.br .beq (.ld .lw (.mvar 1) (plus (.var 38) 12)) (.var 4)) (by decide)))
    (eq_of_fact (shapes (.br .beq (.ld .lw (.mvar 1) (plus (.var 38) 16)) (.var 30)) (by decide)))

/-- A load may see the store address before the shape loads normalize. -/
def rawLoadFrameRows : TabN :=
  (List.range 30).map fun i =>
    (framePath ++ factsPath shapeFacts,
      norm (disjT (PairCellFrame.slot (2040 + 8 * i)) PairCellFrame.rawOut 8 1), true)

theorem rawLoadFrameRows_ok : TabNOk rawLoadFrameRows := by
  intro row member ρ hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  have same := raw_output_cell hp
  have checked := loadFrameRows_ok _ (List.mem_map.mpr ⟨i, hi, rfl⟩) ρ
    (fun q h => hp q (List.mem_append_left _ h))
  rw [norm_B] at checked ⊢
  simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit,
    Bool.or_false, andT, Tm.B_bnot, Tm.B_br, Tm.W_rop, evalR, Tm.W_lit, same] at checked ⊢
  exact checked


private def descriptorCellPath (base : Nat) :=
  (framePath ++ factsPath shapeFacts) ++ factsPath [descriptorFact base, descriptorOutputFact base]

/-- Shape fields are unchanged by the cell store. The checked query
accepts either spelling of that store's address. -/
def descriptorOutputLoadRows : TabN :=
  [36, 37, 38].flatMap fun base =>
    [4, 8, 12, 16].flatMap fun field =>
      [cell, PairCellFrame.rawOut].map fun address =>
        (descriptorCellPath base, norm (disjT (plus (.var base) field) address 4 1), true)

theorem descriptorOutputLoadRows_ok : TabNOk descriptorOutputLoadRows := by
  intro row member ρ hp
  obtain ⟨base, _, hb⟩ := List.mem_flatMap.mp member
  obtain ⟨field, hf, hfield⟩ := List.mem_flatMap.mp hb
  obtain ⟨address, ha, rfl⟩ := List.mem_map.mp hfield
  have coords : (factsPath coordinates).Holds ρ := fun e he =>
    hp e (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ he))))
  have desc := fact_of (fun e he => hp e (List.mem_append_right _ he))
    (show descriptorFact base ∈ [descriptorFact base, descriptorOutputFact base] from List.mem_cons_self ..)
  have gaps := fact_of (fun e he => hp e (List.mem_append_right _ he))
    (show descriptorOutputFact base ∈ [descriptorFact base, descriptorOutputFact base] by simp)
  have fit : field + 4 < 24 := by simp at hf; rcases hf with rfl | rfl | rfl | rfl <;> decide
  have separated := descriptor_output_cell coords desc gaps fit
  rw [norm_B]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact separated
  · have same := raw_output_cell (fun e he => hp e (List.mem_append_left _ he))
    simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit,
      Bool.or_false, andT, Tm.B_bnot, Tm.B_br, Tm.W_rop, evalR, Tm.W_lit, same] at separated ⊢
    exact separated

def segmentDec : Path → Tm → Option Bool :=
  decTabSub frameRows Person.Fast.PairCellLeft.checkedSegmentDec

theorem segmentDec_sound : DecSound segmentDec :=
  decTabSub_sound frameRows_ok Person.Fast.PairCellLeft.checkedSegmentDec_sound

/-- Resolve the stack slot queries on the active disjoint cut. These are
the same store addresses that the legacy frame table checked. -/
theorem stack_rows_accepted :
    (List.range 30).all (fun i =>
      segmentDec (factsPath spec.C.facts)
        (norm (disjT Person.Conv.FastPath.PairCell.Frame.outCell (Person.Conv.FastPath.PairCell.Frame.slot (2040 + 8 * i)) 1 8))
        == some true) = true := by
  decide +kernel

#print axioms stack_rows_accepted
#print axioms frameRows_ok
#print axioms visit_checked
#print axioms dec_sound
end Person.Fast.DisjointLeftVisit
