import Person.Conv.Arithmetic.LeftVisit
import Std.Tactic.BVDecide
import NoCompiler.Rel.Symbolic.Term

/-! Hand arithmetic for R's visit facts. -/
namespace Person.NestArith
open NoCompiler NoCompiler.Rel

/-- Two row-major positions with in-row offsets below `OD` agree only when both parts do. -/
theorem blk {p p' x x' OD : Nat} (hx : x < OD) (hx' : x' < OD) (h : p * OD + x = p' * OD + x') :
    p = p' ∧ x = x' := by
  rcases Nat.lt_trichotomy p p' with hl | rfl | hl
  · have : (p + 1) * OD ≤ p' * OD := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at this; omega
  · omega
  · have : (p' + 1) * OD ≤ p * OD := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at this; omega

theorem rowR {p P x OD : Nat} (hp : p < P) (hx : x < OD) : p * OD + x < P * OD := by
  have : (p + 1) * OD ≤ P * OD := Nat.mul_le_mul_right _ hp
  rw [Nat.succ_mul] at this; omega

/-- `srlw OD 1`, twice, is `OD` for an even `OD ≤ 256`. -/
theorem srlw_half (OD : BitVec 64) (h : OD.toNat ≤ 256) (he : OD &&& 1#64 = 0#64) :
    evalRW .srlw OD 1#64 * 2#64 = OD ∧ (evalRW .srlw OD 1#64).toNat * 2 = OD.toNat := by
  have hb : OD ≤ 256#64 := BitVec.le_def.2 (by simpa using h)
  have e : evalRW .srlw OD 1#64 * 2#64 = OD := by simp [evalRW, w32]; bv_decide
  have hs : evalRW .srlw OD 1#64 ≤ 128#64 := by simp [evalRW, w32]; bv_decide
  refine ⟨e, ?_⟩
  have hs' := BitVec.le_def.1 hs
  simp only [BitVec.toNat_ofNat] at hs'
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by simp; omega)] at this
  simpa using this

theorem mulN' (a b : BitVec 64) (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem offEq (O qA qB j j' ea eb : BitVec 64) (A B : Nat) (hA : qA.toNat = A) (hB : qB.toNat = B)
    (pa : A ≤ 4194304) (pb : B ≤ 4194304) (hj : j.toNat < 128) (hj' : j'.toNat < 128)
    (hea : ea.toNat ≤ 1) (heb : eb.toNat ≤ 1) (e : O + qA + 2#64 * j + ea = O + qB + 2#64 * j' + eb) :
    A + 2 * j.toNat + ea.toNat = B + 2 * j'.toNat + eb.toNat := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc] at e
  have e2 : qA + (2#64 * j + ea) = qB + (2#64 * j' + eb) := by
    have := congrArg (· - O) e; simpa [BitVec.add_comm O, BitVec.add_sub_cancel] using this
  have e3 := congrArg BitVec.toNat e2
  have m1 : (2#64 * j).toNat = 2 * j.toNat := by rw [BitVec.toNat_mul]; simp; omega
  have m2 : (2#64 * j').toNat = 2 * j'.toNat := by rw [BitVec.toNat_mul]; simp; omega
  rw [BitVec.toNat_add, BitVec.toNat_add, m1, Nat.mod_eq_of_lt (by omega), hA,
    BitVec.toNat_add, BitVec.toNat_add, m2, Nat.mod_eq_of_lt (by omega : 2 * j'.toNat + eb.toNat < 2 ^ 64), hB] at e3
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e3
  omega

theorem blk2 {p p' j j' c d OD : Nat} (hc : c ≤ 1) (hd : d ≤ 1) (h1 : 2 * j + 1 < OD) (h2 : 2 * j' + 1 < OD)
    (e : p * OD + 2 * j + c = p' * OD + 2 * j' + d) : p = p' ∧ j = j' := by
  have e' : p * OD + (2 * j + c) = p' * OD + (2 * j' + d) := by omega
  have := blk (x := 2 * j + c) (x' := 2 * j' + d) (by omega) (by omega) e'
  omega

theorem c0form (x : BitVec 64) : x + 1#64 + 0xffffffffffffffff#64 * 1#64 = x + 0#64 := by bv_decide
theorem c1form (x : BitVec 64) : x + 1#64 = x + 1#64 := rfl

end Person.NestArith
