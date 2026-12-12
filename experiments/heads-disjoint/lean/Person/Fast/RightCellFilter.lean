import Person.Conv.FastPath.Right.DisjointVisit
import Person.Fast.OperandGapFacts
import Person.Fast.RightCellReplay
open NoCompiler.ISA.RV64

/-! Byte footprints for the filter rows used by the candidate's packed
cell. A row may be on either side of the output and stack. -/
namespace Person.Fast.RightCellFilter
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Conv.FastPath.Right.OutputZoneRows (coordinateFacts)

def filterRegion (ρ : Env) : Region :=
  ⟨ρ.w 16, (ρ.w 30 * ρ.w 31).toNat⟩

theorem row_byte {ρ : Env} {channel i : Word}
    (channels : (ρ.w 30).toNat ≤ 256) (depth : (ρ.w 31).toNat ≤ 256)
    (row : channel.toNat < (ρ.w 30).toNat) (byte : i.toNat < (ρ.w 31).toNat) :
    (filterRegion ρ).mem (ρ.w 16 + channel * ρ.w 31 + i) := by
  have index := Person.NestArith.rowR row byte
  have full := Nat.mul_le_mul channels depth
  change (ρ.w 16 + channel * ρ.w 31 + i - ρ.w 16).toNat < (ρ.w 30 * ρ.w 31).toNat
  have difference : ρ.w 16 + channel * ρ.w 31 + i - ρ.w 16 = channel * ρ.w 31 + i := by
    bv_omega
  rw [difference, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
    Nat.mod_eq_of_lt (by omega : channel.toNat * (ρ.w 31).toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : channel.toNat * (ρ.w 31).toNat + i.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (ρ.w 30).toNat * (ρ.w 31).toNat < 2 ^ 64)]
  exact index

/-- The filter byte misses both output cells and the scratch frame.
The output disjointness comes from the checked operand gaps. The full
frame disjointness is the typed filter capability's frame obligation. -/
theorem outside_cell_writes {ρ : Env} {channel i : Word}
    (coords : (factsPath Person.Conv.FastPath.Right.OutputZoneRows.coordinateFacts).Holds ρ)
    (gaps : ∀ f ∈ OperandGapFacts.facts, f.B ρ = true)
    (stack : ∀ x, (filterRegion ρ).mem x → ¬ (zoneR (ρ.w 2) 0 2384).mem x)
    (channels : (ρ.w 30).toNat ≤ 256) (depth : (ρ.w 31).toNat ≤ 256)
    (row : channel.toNat < (ρ.w 30).toNat) (byte : i.toNat < (ρ.w 31).toNat) :
    let x := ρ.w 16 + channel * ρ.w 31 + i
    ¬ (zoneR (ρ.w 2) 0 136).mem x ∧
      ∀ c ∈ [Person.ConvNest.c0R, Person.ConvNest.c1R], c.W ρ ≠ x := by
  have inside := row_byte channels depth row byte
  apply DisjointVisit.read_misses_stores coords inside
  · intro x member
    exact OperandGapFacts.outside_output gaps
      (show (6, 16, .rop .mul (.var 30) (.var 31)) ∈ OperandGapFacts.sources by decide) member
  · intro x member small
    exact stack x member (zoneR_mono (by decide) (by decide) (by decide) small)


/-- The disjointness needed for repeated packing is inherited from the
typed filter capability and the same block words used at rank zero. -/
theorem frame_of_entry {s : State} {ρ : Env} {T : Typed.TokEnv}
    {ι : Typed.Val} {F : Typed.TokFp}
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s) (guard : Person.ConvGuard.Guard s)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (shared : ∀ j, j < 32 → ρ.w j = FirstCellInputs.blockWords s j) :
    ∀ x, (filterRegion ρ).mem x → ¬ (zoneR (ρ.w 2) 0 2384).mem x := by
  obtain ⟨_, _, _, _, _, d, _, _, od, _⟩ := (Person.ConvGuard.spec_of_guard s guard).bounds
  intro x inFilter hit
  change (x - ρ.w 16).toNat < (ρ.w 30 * ρ.w 31).toNat at inFilter
  rw [shared 16 (by decide), shared 30 (by decide), shared 31 (by decide)] at inFilter
  change (x - OperandRanges.address s 6).toNat <
    (BitVec.ofNat 64 (Person.ConvGuard.OD s) * BitVec.ofNat 64 (Person.ConvGuard.D s)).toNat at inFilter
  have small := Nat.mul_le_mul od d
  rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at inFilter
  have member : (6 : Nat) ∈ OperandRanges.arrays := by decide
  have out := (OperandRanges.outside pre layout member inFilter).1
  apply out
  rw [shared 2 (by decide)] at hit
  change (⟨(s.reg 2 - 2384#64) - 0#64, 2384⟩ : Region).mem x at hit
  rw [BitVec.sub_zero] at hit
  exact hit


theorem lane_outside_cell_writes {ρ : Env} {i : Word} (lane : Fin 2)
    (coords : (factsPath Person.Conv.FastPath.Right.OutputZoneRows.coordinateFacts).Holds ρ)
    (gaps : ∀ f ∈ OperandGapFacts.facts, f.B ρ = true)
    (stack : ∀ x, (filterRegion ρ).mem x → ¬ (zoneR (ρ.w 2) 0 2384).mem x)
    (depth : (ρ.w 31).toNat ≤ 256) (byte : i.toNat < (ρ.w 31).toNat) :
    let x := ρ.w 16 + (2#64 * ρ.w 39 + BitVec.ofNat 64 lane.val) * ρ.w 31 + i
    ¬ (zoneR (ρ.w 2) 0 136).mem x ∧
      ∀ c ∈ [Person.ConvNest.c0R, Person.ConvNest.c1R], c.W ρ ≠ x := by
  have channels := Person.ConvNest.fact_of coords
    (show NLemma.leT (.var 30) (.lit 256) ∈ coordinateFacts by decide)
  have odd := Person.ConvNest.fact_of coords
    (show .br .bltu (.rop .add (.rop .mul (.lit 2) (.var 39)) (.lit 1)) (.var 30)
      ∈ coordinateFacts by decide)
  have pair := Person.ConvNest.fact_of coords
    (show .br .bltu (.var 39) (.lit 128) ∈ coordinateFacts by decide)
  simp only [NLemma.leT_B, Tm.W_var, Tm.W_lit] at channels
  simp only [Tm.B_br, Tm.W_var, Tm.W_lit, Tm.W_rop, evalBr, evalR, BitVec.ult] at odd pair
  have small : (ρ.w 39).toNat < 128 := of_decide_eq_true pair
  have last := of_decide_eq_true odd
  have noWrap (j : Nat) (hj : j < 2) :
      (2#64 * ρ.w 39 + BitVec.ofNat 64 j).toNat = 2 * (ρ.w 39).toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    change ((2 * (ρ.w 39).toNat) % 2 ^ 64 + j % 2 ^ 64) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 39).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  change (2#64 * ρ.w 39 + BitVec.ofNat 64 1).toNat < _ at last
  rw [noWrap 1 (by decide)] at last
  apply outside_cell_writes coords gaps stack (of_decide_eq_true channels) depth _ byte
  rw [noWrap lane.val lane.isLt]
  have bound := lane.isLt
  omega


open Person.ConvNest (c0R c1R)

/-- The concrete two-lane replay preserves the packed word and the source
bytes for its current pair. This works for a pixel continuation, where
the pair index and pack base are unchanged. -/
theorem packed_word_after_visit {s u : State} {ρ : Env} {i : Word}
    (visit : RightCellReplay.PairFinished s u)
    (even : s.reg 23 - 1#64 = c0R.W ρ) (odd : s.reg 23 = c1R.W ρ)
    (coords : (factsPath coordinateFacts).Holds ρ)
    (gaps : ∀ f ∈ OperandGapFacts.facts, f.B ρ = true)
    (stack : ∀ x, (filterRegion ρ).mem x → ¬ (zoneR (ρ.w 2) 0 2384).mem x)
    (cells : 2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat)
    (depth : (ρ.w 31).toNat ≤ 256) (byte : i.toNat < (ρ.w 31).toNat) :
    let addr := ρ.w 2 + 136#64 + 8#64 * i
    let lo := ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + i
    let hi := ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + ρ.w 31 + i
    loadVal .ld u.mem addr = loadVal .ld s.mem addr ∧
    u.mem lo = s.mem lo ∧ u.mem hi = s.mem hi := by
  dsimp only
  have frame (x : Word) (off : ∀ c ∈ [c0R, c1R], c.W ρ ≠ x) :
      u.mem x = s.mem x := by
    apply visit.2 x
    · rw [even]
      exact Ne.symm (off c0R (by simp))
    · rw [odd]
      exact Ne.symm (off c1R (by simp))
  have low := frame _ (lane_outside_cell_writes (0 : Fin 2) coords gaps stack depth byte).2
  have high := frame _ (lane_outside_cell_writes (1 : Fin 2) coords gaps stack depth byte).2
  change u.mem (ρ.w 16 + (2#64 * ρ.w 39 + 0#64) * ρ.w 31 + i) =
    s.mem (ρ.w 16 + (2#64 * ρ.w 39 + 0#64) * ρ.w 31 + i) at low
  change u.mem (ρ.w 16 + (2#64 * ρ.w 39 + 1#64) * ρ.w 31 + i) =
    s.mem (ρ.w 16 + (2#64 * ρ.w 39 + 1#64) * ρ.w 31 + i) at high
  have index : i.toNat < 256 := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply NoCompiler.Rel.loadVal_congr
    apply Machine.readLE_congr
    intro j hj
    exact frame _ (FirstCellLayout.packed_byte_separated_of_cells cells index hj).2
  · simpa only [BitVec.add_zero] using low
  · simpa only [BitVec.add_mul, BitVec.one_mul, ← BitVec.add_assoc] using high


/-- Reestablish the packed-buffer part of the next pixel's cut. The
remaining cut registers and saved slots are independent obligations. -/
theorem preserve_buffer {s u : State} {ρ next : Env}
    (visit : RightCellReplay.PairFinished s u)
    (even : s.reg 23 - 1#64 = c0R.W ρ) (odd : s.reg 23 = c1R.W ρ)
    (coords : (factsPath coordinateFacts).Holds ρ)
    (gaps : ∀ f ∈ OperandGapFacts.facts, f.B ρ = true)
    (stack : ∀ x, (filterRegion ρ).mem x → ¬ (zoneR (ρ.w 2) 0 2384).mem x)
    (cells : 2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat)
    (depth : (ρ.w 31).toNat ≤ 256)
    (memBefore : ρ.m 1 = s.mem) (memAfter : next.m 1 = u.mem)
    (sp : next.w 2 = ρ.w 2) (filter : next.w 16 = ρ.w 16)
    (count : next.w 31 = ρ.w 31) (pair : next.w 39 = ρ.w 39)
    (old : PairCellRightSegment.bufferInv.Holds 1 ρ) :
    PairCellRightSegment.bufferInv.Holds 1 next := by
  intro i hi
  change i < next.w 31 at hi
  rw [count] at hi
  have saved := packed_word_after_visit visit even odd coords gaps stack cells depth (BitVec.lt_def.mp hi)
  have packed := old i hi
  change loadVal .ld (ρ.m 1) (ρ.w 2 + 136#64 + 8#64 * i) =
    (loadVal .lb (ρ.m 1) (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + ρ.w 31 + i) <<< 24) +
    loadVal .lb (ρ.m 1) (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + i) at packed
  change loadVal .ld (next.m 1) (next.w 2 + 136#64 + 8#64 * i) =
    (loadVal .lb (next.m 1) (next.w 16 + (2#64 * next.w 39) * next.w 31 + next.w 31 + i) <<< 24) +
    loadVal .lb (next.m 1) (next.w 16 + (2#64 * next.w 39) * next.w 31 + i)
  rw [memBefore] at packed
  rw [memAfter, sp, filter, count, pair, saved.1, packed]
  simp only [loadVal, Machine.readLE, saved.2.1, saved.2.2]

end Person.Fast.RightCellFilter
