import Person.Fast.FirstCellEnv
import Person.Fast.FirstCellInputs
open NoCompiler.ISA.RV64

namespace Person.Fast.FirstCellScalars
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open FirstCellEnv FirstCellInputs
open Person.ConvGuard (H W D OD)

/-- The checked first-cell prelude initializes the arithmetic rows. The
remaining rows concern the independent memory layout. -/
theorem arithmetic_rows {s v : State} (guard : Person.ConvGuard.Guard s)
    (pixels : v.reg 20 = blockWords s 3 * blockWords s 4)
    (chunks : loadVal .ld v.mem (v.reg 2 + 112#64) = BitVec.ofNat 64 (D s / 8))
    (stackLo : 2384 ≤ (s.reg 2).toNat)
    (stackHi : (s.reg 2).toNat ≤ 0x1000000000000000) :
    ∀ f ∈ (PairCellRightFrame.cutFacts.take 18).filter (· != FirstCellLayout.orderedOutput), f.B (headEnv (blockWords s) v) = true := by
  obtain ⟨h0, h1, w0, w1, d0, d1, d8, od0, od1, od2⟩ :=
    (Person.ConvGuard.spec_of_guard s guard).bounds
  have hw := Nat.mul_le_mul h1 w1
  have hwPos := Nat.mul_pos (by omega : 0 < H s) (by omega : 0 < W s)
  have v41 : v.reg 20 = BitVec.ofNat 64 (H s * W s) := by
    rw [pixels]
    exact (BitVec.ofNat_mul _ _).symm
  have v30 : (BitVec.ofNat 64 (OD s) &&& 1#64) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : OD s < 2^64)]
    change OD s &&& (2 ^ 1 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact od2
  have v31 : BitVec.ofNat 64 (D s) = 8#64 * BitVec.ofNat 64 (D s / 8) := by
    rw [← BitVec.ofNat_mul]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have stack : (s.reg 2 - 2384#64).toNat < 0x1000000000000000 := by
    have fit : 2384#64 ≤ s.reg 2 := BitVec.le_def.mpr (by exact stackLo)
    rw [BitVec.toNat_sub_of_le fit]
    change (s.reg 2).toNat - 2384 < 0x1000000000000000
    omega
  have chunkPin : loadVal .ld v.mem (v.reg 2 + 112) = BitVec.ofNat 64 (D s / 8) := chunks
  intro f hf
  change f ∈ [
    .br .bltu (.var 40) (.var 41),
    .br .bltu (.var 39) (.lit 128),
    .br .bltu (.rop .add (.rop .mul (.lit 2) (.var 39)) (.lit 1)) (.var 30),
    .br .beq (.rop .and (.var 30) (.lit 1)) (.lit 0),
    .br .beq (.var 41) (.rop .mul (.var 3) (.var 4)),
    .br .beq (.var 31) (.rop .mul (.lit 8) (.var 42)),
    .bnot (.br .bltu (.var 42) (.lit 1)),
    .bnot (.br .bltu (.lit 32) (.var 42)),
    .bnot (.br .bltu (.var 3) (.lit 1)),
    .bnot (.br .bltu (.lit 128) (.var 3)),
    .bnot (.br .bltu (.var 4) (.lit 1)),
    .bnot (.br .bltu (.lit 128) (.var 4)),
    .bnot (.br .bltu (.var 30) (.lit 2)),
    .bnot (.br .bltu (.lit 256) (.var 30)),
    .bnot (.br .bltu (.var 31) (.lit 8)),
    .bnot (.br .bltu (.lit 256) (.var 31)),
    .br .bltu (.var 2) (.lit 0x1000000000000000)] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_rop, Tm.W_lit,
      evalBr, evalR, headEnv, blockWords, blockWordsOf, ite_true, ite_false,
      beq_iff_eq, BitVec.ult, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, chunkPin, BitVec.mul_zero, BitVec.zero_add]
  · rw [v41, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : H s * W s < 2^64)]
    exact hwPos
  · change 1 < OD s % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact v30
  · exact pixels
  · exact v31
  · change ¬ (D s / 8) % 2^64 < 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change ¬ 32 < (D s / 8) % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change ¬ H s % 2^64 < 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change ¬ 128 < H s % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change ¬ W s % 2^64 < 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change ¬ 128 < W s % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change ¬ OD s % 2^64 < 2
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change ¬ 256 < OD s % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change ¬ D s % 2^64 < 8
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change ¬ 256 < D s % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact stack

#print axioms arithmetic_rows
end Person.Fast.FirstCellScalars
