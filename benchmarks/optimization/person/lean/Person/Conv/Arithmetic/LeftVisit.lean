/-! Hand arithmetic for the nest's visit facts (row-major indices in range, no overflow). -/
namespace Person.NestArith

theorem rm_nat {y x oc H W OD : Nat} (hy : y < H) (hx : x < W) (hoc : oc < OD) :
    (y * W + x) * OD + oc < H * W * OD := by
  have h1 : y * W + x < H * W := by
    have : (y + 1) * W ≤ H * W := Nat.mul_le_mul_right _ hy
    rw [Nat.succ_mul] at this; omega
  have : (y * W + x + 1) * OD ≤ H * W * OD := Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at this; omega

theorem hwod {H W OD : Nat} (hH : H ≤ 128) (hW : W ≤ 128) (hOD : OD ≤ 256) : H * W * OD ≤ 2 ^ 22 := by
  have := Nat.mul_le_mul (Nat.mul_le_mul hH hW) hOD
  omega

/-- The L cell's offset `((b·H+y)·W+x)·OD + oc` (b = 0) is below `H·W·OD`, in 64 bits. -/
theorem cellL (O b y x oc H W OD : BitVec 64) (hb : b = 0) (hy : y < H) (hx : x < W) (hoc : oc < OD)
    (hH : H ≤ 128#64) (hW : W ≤ 128#64) (hOD : OD ≤ 256#64) :
    (O + ((b * H + y) * W + x) * OD + oc - O).toNat < (H * W * OD).toNat ∧
    (H * W * OD).toNat = H.toNat * W.toNat * OD.toNat ∧
    (O + ((b * H + y) * W + x) * OD + oc - O).toNat = (y.toNat * W.toNat + x.toNat) * OD.toNat + oc.toNat := by
  subst hb
  have hy' := BitVec.lt_def.1 hy; have hx' := BitVec.lt_def.1 hx; have hoc' := BitVec.lt_def.1 hoc
  have hH' := BitVec.le_def.1 hH; have hW' := BitVec.le_def.1 hW; have hOD' := BitVec.le_def.1 hOD
  simp only [BitVec.toNat_ofNat] at hH' hW' hOD'
  have hb := hwod (H := H.toNat) (W := W.toNat) (OD := OD.toNat) (by omega) (by omega) (by omega)
  have hr := rm_nat hy' hx' hoc'
  have hyw : y.toNat * W.toNat ≤ H.toNat * W.toNat := Nat.mul_le_mul_right _ (by omega)
  have hhw : H.toNat * W.toNat ≤ 2 ^ 14 := by have := Nat.mul_le_mul hH' hW'; omega
  have hyw2 : (y.toNat * W.toNat + x.toNat) * OD.toNat ≤ H.toNat * W.toNat * OD.toNat := by omega
  have e1 : (H * W * OD).toNat = H.toNat * W.toNat * OD.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : H.toNat * W.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have e2 : (O + ((0 * H + y) * W + x) * OD + oc - O) = ((y * W + x) * OD + oc) := by
    have : (0 : BitVec 64) * H = 0 := by simp
    rw [this, show (0 : BitVec 64) + y = y by simp, BitVec.add_assoc]; simp [BitVec.add_comm O, BitVec.add_sub_cancel]
  have e3 : ((y * W + x) * OD + oc).toNat = (y.toNat * W.toNat + x.toNat) * OD.toNat + oc.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul,
      Nat.mod_eq_of_lt (by omega : y.toNat * W.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : y.toNat * W.toNat + x.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (y.toNat * W.toNat + x.toNat) * OD.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  rw [e2, e3, e1]; exact ⟨hr, rfl, rfl⟩

end Person.NestArith
