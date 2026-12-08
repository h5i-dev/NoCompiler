import NoCompiler.Rel.Reorder.Pair

/-!
The certificate of the reorder rule (`reorder` blocks in the certificate text, written by
`nocompiler-rel`'s relcert.rs): the two loop nests (`Spec`), the region the iterations write
(`out`, `len`, entry terms) and the bound on the entry variables of the visit check. `check`
runs the rule's three checks; `sound` is `reorder_full`.
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen

structure ReorderCert where
  left : Spec
  right : Spec
  out : Tm
  len : Tm
  lim : Nat := 64

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)

def ReorderCert.check (R : ReorderCert) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) : Bool :=
  R.left.check I dec cL DL && R.left.visitOk I dec R.out R.len R.lim &&
    R.right.check I dec cR DR && R.right.visitOk I dec R.out R.len R.lim &&
    R.right.zone == R.left.zone &&
    pairCheck I dec R.left R.right (R.left.ends I dec cL DL) (R.right.ends I dec cR DR) R.out R.len

end

/-- **The certificate, sound**: two nests started at their first head visits on the same memory
    reach their exits with memories equal outside the zone. -/
theorem ReorderCert.sound {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT}
    {dec : Path → Tm → Option Bool} (hI : Sym M I) (hdec : DecSound dec) {R : ReorderCert}
    {cL cR : Img} {DL DR : DomT} (hck : R.check I dec cL DL cR DR = true)
    (w0 : Nat → Word) {NL NR : Nat} (hNL : 0 < NL) (hNR : 0 < NR)
    {u0 v0 sfL sfR : M.S} {nL nR : Nat}
    (hiL : R.left.Inv M I w0 NL 0 u0) (hiR : R.right.Inv M I w0 NR 0 v0)
    (runL : Core.Run.N (M.step cL) (M.inD DL) nL u0 sfL)
    (runR : Core.Run.N (M.step cR) (M.inD DR) nR v0 sfR)
    (h0 : M.mem u0 = M.mem v0) :
    ∃ uE vE, R.left.Exit M uE ∧ R.right.Exit M vE ∧ Core.Steps (M.step cL) (M.inD DL) u0 uE ∧
      Core.Steps (M.step cR) (M.inD DR) v0 vE ∧
      ∀ x, ¬ R.left.Z I w0 x → M.mem uE x = M.mem vE x := by
  unfold ReorderCert.check at hck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨hcL, hvL⟩, hcR⟩, hvR⟩, hz⟩, hp⟩ := hck
  exact reorder_full hI hdec hcL hvL hcR hvR hz hp w0 hNL hNR hiL hiR runL runR h0

end NoCompiler.Rel.Reorder
