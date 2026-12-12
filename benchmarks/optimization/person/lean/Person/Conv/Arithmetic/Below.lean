import Person.Conv.FastPath.Folds

/-! An array `[A, A + n)` that does not wrap and ends at or below `O`: its bytes lie below `O`. -/
namespace Person.NestArith
open NoCompiler

theorem nowrap {A n : Word} (h : A ≤ A + n) : A.toNat + n.toNat < 2 ^ 64 := by
  rw [BitVec.le_def, BitVec.toNat_add] at h
  have := A.isLt; have := n.isLt
  rcases Nat.lt_or_ge (A.toNat + n.toNat) (2 ^ 64) with h1 | h1
  · exact h1
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem below {A O n : Word} (hnw : A ≤ A + n) (hle : A + n ≤ O) {k : Nat} (hk : k < n.toNat) :
    (A + BitVec.ofNat 64 k).toNat = A.toNat + k ∧ A.toNat + k < O.toNat := by
  have hw := nowrap hnw
  rw [BitVec.le_def, BitVec.toNat_add, Nat.mod_eq_of_lt hw] at hle
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end Person.NestArith
