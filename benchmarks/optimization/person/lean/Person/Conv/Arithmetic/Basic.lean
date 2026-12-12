import NoCompiler.ISA.RV64.Rel.Checker.Soundness
import Std.Tactic.BVDecide

/-! # The 32-bit arithmetic of the ConvPerChannel code on small dimensions

Each lemma is a closed bit-vector fact under a bound (`bv_decide`), in the form the step simp
set leaves the instruction's result in.
-/

namespace Person.Conv.Arithmetic.Basic
open NoCompiler

/-- `sext.w`/`lw` of a value below `2^31`. -/
theorem sx (x : Word) (h : x < 0x80000000#64) : (x.setWidth 32).signExtend 64 = x := by
  bv_decide

/-- `mulw` of two dimensions below `2^15`. -/
theorem mulw (x y : Word) (hx : x < 0x8000#64) (hy : y < 0x8000#64) :
    (x.setWidth 32 * y.setWidth 32).signExtend 64 = x * y := by
  bv_decide

/-- `addw` of two values whose sum stays below `2^31`. -/
theorem addw (x y : Word) (hx : x < 0x40000000#64) (hy : y < 0x40000000#64) :
    (x.setWidth 32 + y.setWidth 32).signExtend 64 = x + y := by
  bv_decide

/-- The prologue's `depth / 8` (`sraiw a0, x, 31; srliw a0, a0, 29; addw a0, x, a0; sraiw a0, a0, 3`). -/
theorem div8 (x : Word) (h : x < 0x80000000#64) :
    let a := ((x.setWidth 32).sshiftRight 31).signExtend 64
    let b := ((a.setWidth 32) >>> 29).signExtend 64
    let c := (x.setWidth 32 + b.setWidth 32).signExtend 64
    ((c.setWidth 32).sshiftRight 3).signExtend 64 = x >>> 3 := by
  intro a b c
  simp only [a, b, c]
  bv_decide

/-- `x >>> 3` and `x <<< 1` as numbers. -/
theorem shr3 (n : Nat) (h : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 3 = BitVec.ofNat 64 (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem shl1 (n : Nat) (h : 2 * n < 2 ^ 64) : BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Small unsigned and signed comparisons of numbers. -/
theorem ofNat_lt (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  have e : ∀ x, x < 2 ^ 63 → (BitVec.ofNat 64 x).toInt = x := fun x hx => by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)] <;> omega
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, e a ha, e b hb]
  simp

theorem ofNat_ult (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem zero_slt (b : Nat) (h0 : 0 < b) (hb : b < 2 ^ 63) :
    (0 : Word).slt (BitVec.ofNat 64 b) = true := by
  have := ofNat_lt 0 b (by omega) hb
  simpa [h0] using this

theorem ofNat_mul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

/-- The prologue's `max(1, W*H)` (`sltu`/`seqz` select) when `W*H ≥ 1`. -/
theorem max1 (n : Nat) (h1 : 1 ≤ n) (h : n < 2 ^ 64) :
    (if (BitVec.ofNat 64 n).ult 1#64 = true then 1#64 else BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  have : (BitVec.ofNat 64 n).ult 1#64 = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; simp; omega
  simp [this]

theorem shl1' (n : Nat) (h : 2 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) := shl1 n h

/-- `D / 8` as the prologue computes it, for `D < 2^31` (the step simp set's form). -/
theorem div8' (n : Nat) (h : n < 2 ^ 31) :
    BitVec.signExtend 64 ((BitVec.setWidth 32 (BitVec.signExtend 64
      (BitVec.setWidth 32 (BitVec.ofNat 64 n) + BitVec.setWidth 32 (BitVec.signExtend 64
        (BitVec.setWidth 32 (BitVec.signExtend 64
          ((BitVec.setWidth 32 (BitVec.ofNat 64 n)).sshiftRight 31)) >>> 29))))).sshiftRight 3)
      = BitVec.ofNat 64 (n / 8) := by
  rw [← shr3 n (by omega)]
  have hx : BitVec.ofNat 64 n < 0x80000000#64 := by
    rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 n = x at hx ⊢
  bv_decide

end Person.Conv.Arithmetic.Basic
