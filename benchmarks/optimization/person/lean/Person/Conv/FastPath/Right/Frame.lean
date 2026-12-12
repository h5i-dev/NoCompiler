import Person.Generated.Replay.Right
import Person.Conv.FastPath.Right.VisitTable
import Person.Conv.Arithmetic.Below

/-! The odd lane's requant parameters are outside the preceding even store. -/

namespace Person.Fast.PairCellRightFrame

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvNest

/-- Cut facts needed independently of the requant shift precondition. -/
def cutFacts : List Tm :=
  Person.Generated.Replay.Right.replaySpec.C.facts.take 3 ++ Person.Generated.Replay.Right.replaySpec.C.facts.drop 7

abbrev path := factsPath cutFacts

def evenStore : Tm :=
  .rop .add (.rop .add (.var 29) (.rop .mul (.lit 2) (.var 39)))
    (.rop .mul (.var 40) (.var 30))

def parameterAddr (k : Nat) (lane : Fin 2) : Tm :=
  .rop .add (.rop .add (.var k) (.rop .mul (.lit 8) (.var 39)))
    (.lit (BitVec.ofNat 64 (4 * lane.val)))

def storeAddr (lane : Fin 2) : Tm := .rop .add evenStore (.lit (BitVec.ofNat 64 lane.val))

private def arrayEnd (k : Nat) : Tm := .rop .add (.var k) (.rop .mul (.lit 4) (.var 30))

theorem read_separated {ρ : Env} (hp : path.Holds ρ) {k : Nat}
    (hk : k ∈ ([11, 12, 17] : List Nat)) (readLane writeLane : Fin 2) :
    (disjT (parameterAddr k readLane) (storeAddr writeLane) 4 1).B ρ = true := by
  have hf : P0R.Holds ρ := by
    have sub : P0R.all (fun q => path.contains q) = true := by native_decide
    intro q hq
    exact hp q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  have h := headR hf
  have offsets := offR hf
  have ps : ∀ k ∈ ([11, 12, 17] : List Nat),
      Tm.bnot (.br .bltu (arrayEnd k) (.var k)) ∈ cutFacts ∧
      Tm.bnot (.br .bltu (.var 29) (arrayEnd k)) ∈ cutFacts := by
    native_decide
  have pa := fact_of hp (ps k hk).1
  have po := fact_of hp (ps k hk).2
  have noWrap : Tm.bnot (.br .bltu
      (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30)))
      (.var 29)) ∈ cutFacts := by native_decide
  have ow := fact_of hp noWrap
  simp only [arrayEnd, Tm.B_bnot, Tm.B_br, evalBr, Tm.W_var, Tm.W_rop, Tm.W_lit, evalR,
    Bool.not_eq_true', BitVec.ult] at pa po ow
  have n1 : ρ.w k ≤ ρ.w k + 4#64 * ρ.w 30 :=
    BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false pa))
  have n2 : ρ.w k + 4#64 * ρ.w 30 ≤ ρ.w 29 :=
    BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false po))
  have on : ρ.w 29 ≤ ρ.w 29 + ρ.w 3 * ρ.w 4 * ρ.w 30 :=
    BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false ow))
  have outLimit := Person.NestArith.nowrap on
  have parameter := Person.NestArith.nowrap n1
  have scaled : (4#64 * ρ.w 30).toNat = 4 * (ρ.w 30).toNat := by
    rw [BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt (by change 4 * (ρ.w 30).toNat < 2 ^ 64; omega)
  have n2Nat := BitVec.le_def.mp n2
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt parameter, scaled] at n2Nat
  let a := (parameterAddr k readLane).W ρ
  let b := (storeAddr writeLane).W ρ
  have ir := readLane.isLt
  have iw := writeLane.isLt
  have an : a.toNat = (ρ.w k).toNat + 8 * (ρ.w 39).toNat + 4 * readLane.val := by
    simp only [a, parameterAddr, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat]
    change (((ρ.w k).toNat + (8 * (ρ.w 39).toNat) % 2 ^ 64) % 2 ^ 64 + (4 * readLane.val) % 2 ^ 64) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : 8 * (ρ.w 39).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ρ.w k).toNat + 8 * (ρ.w 39).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (a := 4 * readLane.val) (by omega), Nat.mod_eq_of_lt (by omega)]
  have bn : b.toNat = (ρ.w 29).toNat + 2 * (ρ.w 39).toNat +
      (ρ.w 40 * ρ.w 30).toNat + writeLane.val := by
    simp only [b, storeAddr, evenStore, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [BitVec.toNat_mul]
    change ((((ρ.w 29).toNat + (2 * (ρ.w 39).toNat) % 2 ^ 64) % 2 ^ 64 +
      (ρ.w 40 * ρ.w 30).toNat) % 2 ^ 64 + writeLane.val % 2 ^ 64) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 39).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ρ.w 29).toNat + 2 * (ρ.w 39).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ρ.w 29).toNat + 2 * (ρ.w 39).toNat +
        (ρ.w 40 * ρ.w 30).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (a := writeLane.val) (by omega), Nat.mod_eq_of_lt (by omega)]
  have anext : (a + 4#64).toNat = a.toNat + 4 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change a.toNat + 4 < 2 ^ 64; omega)
  have order₁ : (a + 4#64).ult a = false := by
    rw [BitVec.ult, anext]
    simp
  have order₂ : b.ult (a + 4#64) = false := by
    rw [BitVec.ult, anext, an, bn]
    exact decide_eq_false (by omega)
  simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit,
    Bool.or_false, Bool.or_eq_true]
  right
  simp only [andT, Tm.B_bnot, orT_B, Bool.not_or, Bool.not_not, Bool.and_eq_true,
    Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true']
  exact ⟨order₁, order₂, by simp [BitVec.ult]⟩

def rows : TabN := ([11, 12, 17] : List Nat).flatMap fun k =>
  ([0, 1] : List (Fin 2)).flatMap fun r =>
    ([0, 1] : List (Fin 2)).map fun w =>
      (path, norm (disjT (parameterAddr k r) (storeAddr w) 4 1), true)

theorem rows_sound : TabNOk rows := by
  intro row hm ρ hp
  obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨r, _, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
  exact (norm_B _ _).trans (read_separated hp hk r w)

private def rankSlot : Tm := .rop .add (.var 2) (.lit 16)

/-- A lane writes one byte of the nonwrapping output range. This
calculation uses no ordering between output and stack. -/
theorem storeAddr_output_range {ρ : Env} (hp : path.Holds ρ) (lane : Fin 2) :
    (ρ.w 29).toNat ≤ ((storeAddr lane).W ρ).toNat ∧
      ((storeAddr lane).W ρ).toNat <
        (ρ.w 29).toNat + (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat := by
  have hf : P0R.Holds ρ := by
    have sub : P0R.all (fun q => path.contains q) = true := by native_decide
    intro q hq
    exact hp q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, hj, _, _, _, _, _, _, _, _⟩ := headR hf
  obtain ⟨hPixel, offset, hSize, size⟩ := offR hf
  have ordered := fact_of hp (by native_decide :
    Tm.bnot (.br .bltu
      (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30)))
      (.var 29)) ∈ cutFacts)
  simp only [Tm.B_bnot, Tm.B_br, evalBr, Tm.W_var, Tm.W_rop, evalR,
    Bool.not_eq_true', BitVec.ult] at ordered
  have nowrap := Person.NestArith.nowrap (BitVec.le_def.mpr
    (Nat.le_of_not_gt (of_decide_eq_false ordered)))
  rw [hSize] at nowrap
  let a := (storeAddr lane).W ρ
  have il := lane.isLt
  have an : a.toNat = (ρ.w 29).toNat + 2 * (ρ.w 39).toNat +
      (ρ.w 40).toNat * (ρ.w 30).toNat + lane.val := by
    simp only [a, storeAddr, evenStore, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hPixel, BitVec.toNat_mul]
    change ((((ρ.w 29).toNat + (2 * (ρ.w 39).toNat) % 2 ^ 64) % 2 ^ 64 +
      (ρ.w 40).toNat * (ρ.w 30).toNat) % 2 ^ 64 + lane.val % 2 ^ 64) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 39).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ρ.w 29).toNat + 2 * (ρ.w 39).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ρ.w 29).toNat + 2 * (ρ.w 39).toNat +
        (ρ.w 40).toNat * (ρ.w 30).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (a := lane.val) (by omega), Nat.mod_eq_of_lt (by omega)]
  change _ ≤ a.toNat ∧ a.toNat < _
  omega

/-- The old certificate's ordered layout implies the more specific
below-stack corollary used by its existing decision rows. -/
theorem storeAddr_bounds {ρ : Env} (hp : path.Holds ρ) (lane : Fin 2) :
    (ρ.w 29).toNat ≤ ((storeAddr lane).W ρ).toNat ∧
      ((storeAddr lane).W ρ).toNat < (ρ.w 2).toNat := by
  have hf : P0R.Holds ρ := by
    have sub : P0R.all (fun q => path.contains q) = true := by native_decide
    intro q hq
    exact hp q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, _, _, _, _, _, _, _, below, _⟩ := headR hf
  have ordered := fact_of hp (by native_decide :
    Tm.bnot (.br .bltu
      (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30)))
      (.var 29)) ∈ cutFacts)
  simp only [Tm.B_bnot, Tm.B_br, evalBr, Tm.W_var, Tm.W_rop, evalR,
    Bool.not_eq_true', BitVec.ult] at ordered
  have nowrap := Person.NestArith.nowrap (BitVec.le_def.mpr
    (Nat.le_of_not_gt (of_decide_eq_false ordered)))
  rw [(offR hf).2.2.1] at nowrap
  rw [Nat.mod_eq_of_lt nowrap] at below
  obtain ⟨lower, upper⟩ := storeAddr_output_range hp lane
  exact ⟨lower, Nat.lt_of_lt_of_le upper below⟩

theorem storeAddr_below_sp {ρ : Env} (hp : path.Holds ρ) (lane : Fin 2) :
    ((storeAddr lane).W ρ).toNat < (ρ.w 2).toNat := (storeAddr_bounds hp lane).2

/-- The rank slot and either output lane are disjoint when the actual
byte intervals are separated. Either relative ordering is allowed. -/
theorem rankSlot_separated_of_disjoint {ρ : Env} (lane : Fin 2)
    (sp : (ρ.w 2).toNat < 2 ^ 60)
    (storeFits : ((storeAddr lane).W ρ).toNat + 1 < 2 ^ 64)
    (apart : ((storeAddr lane).W ρ).toNat + 1 ≤ (ρ.w 2).toNat + 16 ∨
      (ρ.w 2).toNat + 24 ≤ ((storeAddr lane).W ρ).toNat) :
    (disjT rankSlot (storeAddr lane) 8 1).B ρ = true := by
  let a := (storeAddr lane).W ρ
  let b := rankSlot.W ρ
  have bn : b.toNat = (ρ.w 2).toNat + 16 := by
    simp only [b, rankSlot, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change (ρ.w 2).toNat + 16 < 2 ^ 64; omega)
  have aNext : (a + 1#64).toNat = a.toNat + 1 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt storeFits
  have bLast : (b + 7#64).toNat = b.toNat + 7 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change b.toNat + 7 < 2 ^ 64; omega)
  have bNext : (b + 8#64).toNat = b.toNat + 8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change b.toNat + 8 < 2 ^ 64; omega)
  simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit,
    Bool.or_false, Bool.or_eq_true]
  rcases apart with before | after
  · change a.toNat + 1 ≤ (ρ.w 2).toNat + 16 at before
    left
    simp only [andT, Tm.B_bnot, orT_B, Bool.not_or, Bool.not_not, Bool.and_eq_true,
      Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true']
    refine ⟨?_, ?_, ?_⟩
    · change (a + 1#64).ult a = false
      rw [BitVec.ult, aNext]
      simp
    · change b.ult (a + 1#64) = false
      rw [BitVec.ult, bn, aNext]
      exact decide_eq_false (by omega)
    · change (b + 7#64).ult b = false
      rw [BitVec.ult, bLast]
      simp
  · right
    simp only [andT, Tm.B_bnot, orT_B, Bool.not_or, Bool.not_not, Bool.and_eq_true,
      Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true']
    refine ⟨?_, ?_, ?_⟩
    · change (b + 8#64).ult b = false
      rw [BitVec.ult, bNext]
      simp
    · change a.ult (b + 8#64) = false
      change (ρ.w 2).toNat + 24 ≤ a.toNat at after
      rw [BitVec.ult, bNext, bn]
      exact decide_eq_false (by omega)
    · change (a + 0#64).ult a = false
      simp [BitVec.ult]

private theorem rankSlot_separated {ρ : Env} (hp : path.Holds ρ) (lane : Fin 2) :
    (disjT rankSlot (storeAddr lane) 8 1).B ρ = true := by
  have hf : P0R.Holds ρ := by
    have sub : P0R.all (fun q => path.contains q) = true := by native_decide
    intro q hq
    exact hp q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  have sp := (headR hf).2.2.2.2.2.2.2.2.2
  have below := storeAddr_below_sp hp lane
  exact rankSlot_separated_of_disjoint lane sp (by omega) (.inl (by omega))

def rankRows : TabN :=
  ([0, 1] : List (Fin 2)).map fun w => (path, norm (disjT rankSlot (storeAddr w) 8 1), true)

theorem rankRows_sound : TabNOk rankRows := by
  intro row hm ρ hp
  obtain ⟨lane, _, rfl⟩ := List.mem_map.mp hm
  exact (norm_B _ _).trans (rankSlot_separated hp lane)

/-- The next pair's parameter pointers use `or 4` on an eight-byte
offset, whereas the cut expresses the same offset using addition. -/
private def advancedParameter (k : Nat) : Tm :=
  .br .beq
    (.rop .add
      (.rop .add (.var k) (.rop .mul (.lit 8) (.rop .add (.var 39) (.lit 1)))) (.lit 4))
    (.rop .add (.var k)
      (.rop .or (.lit 4) (.rop .add (.rop .mul (.lit 8) (.var 39)) (.lit 8))))

def pointerRows : TabN :=
  [11, 12, 17].map fun k => ([], norm (advancedParameter k), true)

theorem pointerRows_sound : TabNOk pointerRows := by
  intro row hm ρ _
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
  rw [norm_B]
  simp only [advancedParameter, Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, evalBr,
    beq_iff_eq]
  generalize ρ.w k = base, ρ.w 39 = j
  bv_decide

end Person.Fast.PairCellRightFrame
