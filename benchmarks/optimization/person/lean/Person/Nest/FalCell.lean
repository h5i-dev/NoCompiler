import Person.ConvPlug
import Person.Nest.ValL

/-! `FAL` at L's cell `O + p·OD + oc`: the finish of channel `oc` on pixel `p`'s sum. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvReorder Person.ConvCmp

theorem FAL_cell (fin : (Nat → Word) → (Word → Byte) → Nat → BitVec 32 → BitVec 8) (D8 : (Nat → Word) → Nat)
    (w0 : Nat → Word) (m : Word → Byte) {p oc : Nat} (hout : BCI.R.out.W (env0 w0) = w0 29)
    (hoc : oc < (w0 30).toNat) (hsz : p * (w0 30).toNat + oc < 2 ^ 64) :
    Person.ConvPlug.FAL fin D8 w0 m (w0 29 + BitVec.ofNat 64 (p * (w0 30).toNat + oc)) =
      fin w0 m oc (accL (8 * D8 w0) (fW m (w0 16) (8 * D8 w0) oc) (xIn m (w0 14) (8 * D8 w0) p)) := by
  unfold Person.ConvPlug.FAL FL
  have e : ∀ a b : Word, a + b - a = b := fun a b => by bv_decide
  rw [hout, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
  obtain ⟨h1, h2⟩ := Person.NestVal.Person.NestVal.idxL (p := p) hoc
  rw [h1, h2]

end Person.ConvNest
