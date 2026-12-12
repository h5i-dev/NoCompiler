import NoCompiler.Machine.Memory.Basic

namespace NoCompiler.Rel
open Machine

/-- Byte agreement at equal offsets from two region bases. The caller
supplies access bounds and uses separate invariants for pointer fields. -/
def OffsetAgreement {w : Nat} (baseL baseR : BitVec w) (size : Nat)
    (memL memR : BitVec w → Byte) : Prop :=
  ∀ i < size, memL (baseL + BitVec.ofNat w i) = memR (baseR + BitVec.ofNat w i)

theorem OffsetAgreement.read {w : Nat} {baseL baseR : BitVec w} {size offset width : Nat}
    {memL memR : BitVec w → Byte} (agree : OffsetAgreement baseL baseR size memL memR)
    (fits : offset + width ≤ size) :
    readLE memL (baseL + BitVec.ofNat w offset) width =
      readLE memR (baseR + BitVec.ofNat w offset) width := by
  induction width generalizing offset with
  | zero => rfl
  | succ n ih =>
    have head := agree offset (by omega)
    have tail := ih (offset := offset + 1) (by omega)
    simp only [BitVec.ofNat_add] at tail
    simp only [readLE, head, BitVec.add_assoc]
    exact congrArg (fun value => (memR (baseR + BitVec.ofNat w offset)).toNat + 256 * value) tail

theorem OffsetAgreement.write {w : Nat} {baseL baseR : BitVec w} {size : Nat}
    {memL memR : BitVec w → Byte} (agree : OffsetAgreement baseL baseR size memL memR)
    (offset : BitVec w) (value width : Nat) :
    OffsetAgreement baseL baseR size
      (writeLE memL (baseL + offset) value width)
      (writeLE memR (baseR + offset) value width) := by
  induction width generalizing offset value with
  | zero => exact agree
  | succ n ih =>
    intro i hi
    simp only [writeLE, BitVec.add_assoc]
    by_cases equal : BitVec.ofNat w i = offset
    · simp [equal]
    · have cancel {base : BitVec w} :
          base + BitVec.ofNat w i ≠ base + offset := by
        intro h
        apply equal
        exact (BitVec.add_left_inj base).mp
          (by simpa only [BitVec.add_comm base] using h)
      simp only [ite_eq_right (cancel (base := baseL)), ite_eq_right (cancel (base := baseR))]
      exact ih (offset + 1) (value / 256) i hi

end NoCompiler.Rel
