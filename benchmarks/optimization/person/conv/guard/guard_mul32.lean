/-
Lean proofs of the lemmas in `guard_mul32.lem` (`nocompiler equiv dev lemmas guard_mul32.lem --lean-check`).
-/
import NoCompiler.Machine
import Std.Tactic.BVDecide

open NoCompiler

/-- The high word of `(2^32·x)·(2^32·y)` is `(x mod 2^32)·(y mod 2^32)` (below 2^64). -/
theorem mulhu_shl32 (x y : BitVec 64) :
    (mulhUU ((4294967296 : BitVec 64) * x) ((4294967296 : BitVec 64) * y)) =
      ((x &&& (4294967295 : BitVec 64)) * (y &&& (4294967295 : BitVec 64))) := by
  apply BitVec.eq_of_toNat_eq
  have hx' := x.isLt; have hy' := y.isLt
  simp only [mulhUU, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_and, Nat.shiftRight_eq_div_pow,
    show (4294967296 : BitVec 64).toNat = 4294967296 from rfl,
    show (4294967295 : BitVec 64).toNat = 4294967295 from rfl]
  generalize x.toNat = a at *
  generalize y.toNat = b at *
  have ma : a &&& 4294967295 = a % 4294967296 := Nat.and_two_pow_sub_one_eq_mod a 32
  have mb : b &&& 4294967295 = b % 4294967296 := Nat.and_two_pow_sub_one_eq_mod b 32
  rw [ma, mb]
  have ea : 4294967296 * a % 2 ^ 64 = 4294967296 * (a % 4294967296) := by
    rw [show (2 : Nat) ^ 64 = 4294967296 * 4294967296 from rfl, Nat.mul_mod_mul_left]
  have eb : 4294967296 * b % 2 ^ 64 = 4294967296 * (b % 4294967296) := by
    rw [show (2 : Nat) ^ 64 = 4294967296 * 4294967296 from rfl, Nat.mul_mod_mul_left]
  rw [ea, eb]
  generalize a % 4294967296 = p at *
  generalize b % 4294967296 = q at *
  have hp : p < 4294967296 := by omega
  have hq : q < 4294967296 := by omega
  have hpq : p * q < 4294967296 * 4294967296 := Nat.mul_lt_mul'' hp hq
  have h1 : 4294967296 * p * (4294967296 * q) = (p * q) * 2 ^ 64 := by
    rw [show (2 : Nat) ^ 64 = 4294967296 * 4294967296 from rfl, Nat.mul_mul_mul_comm, Nat.mul_comm]
  have h2 : (p * q) * 2 ^ 64 < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 4294967296 * 4294967296 * 2 ^ 64 from rfl]
    exact Nat.mul_lt_mul_of_pos_right hpq (by decide)
  rw [Nat.mod_eq_of_lt (show 4294967296 * p < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show 4294967296 * q < 2 ^ 128 by omega), h1, Nat.mod_eq_of_lt h2,
    Nat.mul_div_cancel _ (by decide)]

theorem srl_shl32_32 (x : BitVec 64) :
    (((4294967296 : BitVec 64) * x) >>> 32) = (x &&& (4294967295 : BitVec 64)) := by
  bv_decide

theorem srl_shl32_30 (x : BitVec 64) :
    (((4294967296 : BitVec 64) * x) >>> 30) = ((4 : BitVec 64) * (x &&& (4294967295 : BitVec 64))) := by
  bv_decide
