import Person.Conv.Arithmetic.Basic
open NoCompiler.ISA.RV64

/-! # ConvPerChannel: the original's output address

The original stores cell `(b, y, x, oc)` at `out + Offset(output_shape, b, y, x, oc)`, computed in
32 bits (`mulw`/`addw` with the dimensions loaded by `lw`, then `add` to `out`):

    a1 = ((((b·H + y)·W + x)·OD + oc) mod 2^32) sign-extended

`offset_eq`: when the offset is below `2^31` that is the 64-bit offset, so the address is
`out + ((b·H + y)·W + x)·OD + oc`, the candidate's `out + p·OD + oc` for `p = y·W + x` (b = 0).
`offset_lt`: the row-major bound, the offset is below `B·H·W·OD`. Standard axioms (no
`bv_decide`), for the per-cell certificate's address obligation.
-/

namespace Person.Conv.Arithmetic.Address
open NoCompiler

/-- `mulw`. -/
def mulw (a b : Word) : Word := (a.setWidth 32 * b.setWidth 32).signExtend 64
/-- `addw`. -/
def addw (a b : Word) : Word := (a.setWidth 32 + b.setWidth 32).signExtend 64

theorem sext_ofNat (n : Nat) (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    simp only [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem low_ofNat (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem mulw_ofNat (a b : Nat) (h : a * b < 2 ^ 31) :
    mulw (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  unfold mulw
  rw [low_ofNat, low_ofNat, show BitVec.ofNat 32 a * BitVec.ofNat 32 b = BitVec.ofNat 32 (a * b) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod], sext_ofNat _ h]

theorem addw_ofNat (a b : Nat) (h : a + b < 2 ^ 31) :
    addw (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  unfold addw
  rw [low_ofNat, low_ofNat, show BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod], sext_ofNat _ h]

/-- **The original's offset** is the 64-bit row-major offset when that is below `2^31`. -/
theorem offset_eq (b y x oc H W OD : Nat) (hx : x < W) (hoc : oc < OD)
    (h : ((b * H + y) * W + x) * OD + oc < 2 ^ 31) :
    addw (mulw (addw (mulw (addw (mulw (BitVec.ofNat 64 b) (BitVec.ofNat 64 H)) (BitVec.ofNat 64 y))
      (BitVec.ofNat 64 W)) (BitVec.ofNat 64 x)) (BitVec.ofNat 64 OD)) (BitVec.ofNat 64 oc) =
      BitVec.ofNat 64 (((b * H + y) * W + x) * OD + oc) := by
  have hW : 1 ≤ W := by omega
  have hOD : 1 ≤ OD := by omega
  have h3 : ((b * H + y) * W + x) * OD < 2 ^ 31 := by omega
  have h2 : (b * H + y) * W + x < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hOD) h3
  have h1' : (b * H + y) * W < 2 ^ 31 := by omega
  have h1 : b * H + y < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hW) h1'
  have h0 : b * H < 2 ^ 31 := by omega
  rw [mulw_ofNat _ _ h0, addw_ofNat _ _ h1, mulw_ofNat _ _ h1', addw_ofNat _ _ h2,
    mulw_ofNat _ _ h3, addw_ofNat _ _ h]

/-- **Row-major bound**: the offset of an in-range cell is below `B·H·W·OD`. -/
theorem offset_lt (b y x oc B H W OD : Nat) (hb : b < B) (hy : y < H) (hx : x < W) (hoc : oc < OD) :
    ((b * H + y) * W + x) * OD + oc < B * H * W * OD := by
  have e1 : b * H + y < B * H := by
    have : (b + 1) * H ≤ B * H := Nat.mul_le_mul_right _ hb
    rw [Nat.succ_mul] at this; omega
  have e2 : (b * H + y) * W + x < B * H * W := by
    have : (b * H + y + 1) * W ≤ B * H * W := Nat.mul_le_mul_right _ e1
    rw [Nat.succ_mul] at this; omega
  have : ((b * H + y) * W + x + 1) * OD ≤ B * H * W * OD := Nat.mul_le_mul_right _ e2
  rw [Nat.succ_mul] at this; omega

/-- With batch 0 and `p = y·W + x`: the candidate's `p·OD + oc`. -/
theorem offset_b0 (y x oc H W OD : Nat) :
    ((0 * H + y) * W + x) * OD + oc = (y * W + x) * OD + oc := by simp

end Person.Conv.Arithmetic.Address
