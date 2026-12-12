import NoCompiler.ISA.RV64.Model.Spec

/-! Byte disjointness of the output and the block frame, including an
output whose one-past-the-end address is the end of the address space. -/
namespace Person.Conv.Arithmetic.OutputGaps
open NoCompiler

theorem outside_of_region_gaps {out sp x : Word} {len reserved : Nat}
    (room : reserved ≤ (out - sp).toNat) (gap : len ≤ (sp - out).toNat)
    (inside : (x - out).toNat < len) :
    reserved ≤ (x - sp).toNat := by
  have sum : (out - sp).toNat + (sp - out).toNat = 2 ^ 64 := by
    bv_omega
  have eq : x - sp = (out - sp) + (x - out) := by bv_omega
  rw [eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem outside_of_gap {out sp x : Word} {len : Nat}
    (room : 2384 ≤ (out - sp).toNat) (gap : len ≤ (sp - out).toNat)
    (inside : (x - out).toNat < len) :
    2384 ≤ (x - sp).toNat :=
  outside_of_region_gaps room gap inside

theorem gaps_of_disjoint {out sp : Word} {len : Nat} (nonempty : 0 < len)
    (disjoint : ∀ x, (⟨out, len⟩ : Region).mem x → ¬ (⟨sp, 2384⟩ : Region).mem x) :
    2384 ≤ (out - sp).toNat ∧ len ≤ (sp - out).toNat := by
  constructor
  · apply Nat.le_of_not_gt
    intro overlap
    apply disjoint out _ overlap
    change (out - out).toNat < len
    simpa
  · apply Nat.le_of_not_gt
    intro overlap
    apply disjoint sp overlap
    change (sp - sp).toNat < 2384
    simp
end Person.Conv.Arithmetic.OutputGaps
