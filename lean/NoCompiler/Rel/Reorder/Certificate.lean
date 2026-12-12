import NoCompiler.Rel.Reorder.Pair
import NoCompiler.Rel.Reorder.Declarations
import NoCompiler.Rel.Symbolic.Copy
import NoCompiler.Rel.Symbolic.LemmaSound

/-!
The certificate of the reorder rule (`reorder` blocks in the certificate text, written by
`nocompiler-rel`'s relcert.rs): the two loop nests (`Spec`), the region the iterations write
(`out`, `len`, entry terms) and the bound on the entry variables of the visit check. `check`
runs the rule's three checks; `sound` is `reorder_full`.
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

structure ReorderCert where
  left : Spec
  right : Spec
  out : Tm
  len : Tm
  lim : Nat := 64
  /-- Lemma hints (`use` lines): the checks decide with `decLem lemmas dec`. -/
  lemmas : List Hint := []
  /-- Declared summaries of the two sides' jumps (`SumDecl`), checked on every end. -/
  declL : List SumDecl := []
  declR : List SumDecl := []
  /-- Literals over the joint valuation that the per-cell comparison assumes; they must follow
      from the declared summaries (`LinksOk`, a hypothesis of `sound`). -/
  links : List Tm := []

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)

/-- The checks with a decision `dec`. -/
def ReorderCert.checkWith (R : ReorderCert) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) : Bool :=
  R.left.check I dec cL DL && R.left.visitOk I dec R.out R.len R.lim &&
    R.right.check I dec cR DR && R.right.visitOk I dec R.out R.len R.lim &&
    R.right.zone == R.left.zone && R.right.zoneHi == R.left.zoneHi &&
    Spec.declsOk I dec R.left R.declL cL DL && Spec.declsOk I dec R.right R.declR cR DR &&
    pairCheck I dec R.left R.right (R.left.ends I dec cL DL) (R.right.ends I dec cR DR) R.out R.len
      R.links

/-- The hints, and their copies over the other variable namings the checks use: the second
    visit's (`Tm.shift lim`, `visitOk`) and each side's in the per-cell comparison's joint
    valuation (`labL`/`labR`, `pairCheck`). A lemma holds at every instance, so every copy is
    sound anywhere; the copies only make it apply where the terms are named differently. -/
def ReorderCert.hints (R : ReorderCert) : List Hint :=
  let cp (f : Tm → Tm) (h : Hint) : Hint := { h with args := h.args.map f }
  R.lemmas ++ R.lemmas.map (cp (Tm.shift R.lim)) ++ R.lemmas.map (cp (Tm.relabel labL)) ++
    R.lemmas.map (cp (Tm.relabel labR))

/-- The certificate's check: the checks decide with its hints. -/
def ReorderCert.check (R : ReorderCert) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) : Bool :=
  R.checkWith I (decLem R.hints dec) cL DL cR DR

end

/-- **What the links mean**: in the joint valuation of any two start valuations that agree on the
    entry registers and on their start memories outside out ∪ zone, satisfy the heads' facts and
    have the declared sums, the links hold. A semantic statement over the declared terms only
    (no code), proved by hand; trivial without links. -/
def ReorderCert.LinksOk {Img DomT : Type} (I : Isa Img DomT) (R : ReorderCert) : Prop :=
  ∀ ρa ρb : Env, ρb.u = ρa.u → (∀ i, i < 32 → ρb.w i = ρa.w i) →
    (factsPath R.left.C.facts).Holds ρa → (factsPath R.right.C.facts).Holds ρb →
    (∀ y, ¬ (y - R.out.W ρa).toNat < (R.len.W ρa).toNat →
      ¬ (zoneR (ρa.w I.sp) R.left.zone R.left.zoneHi).mem y → ρa.m R.left.C.mem y = ρb.m R.right.C.mem y) →
    (∀ d ∈ R.declL, d.Fact ρa) → (∀ d ∈ R.declR, d.Fact ρb) →
    (∀ B ∈ R.left.bufs, B.Holds R.left.C.mem ρa) → (∀ B ∈ R.right.bufs, B.Holds R.right.C.mem ρb) →
    ∀ l ∈ R.links, l.B (joint ρa ρb) = true

theorem ReorderCert.linksOk_nil {Img DomT : Type} {I : Isa Img DomT} {R : ReorderCert}
    (h : R.links = []) : R.LinksOk I := by
  intro _ _ _ _ _ _ _ _ _ _ _ l hl; rw [h] at hl; cases hl

theorem declsOk_facts {Img DomT : Type} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
    (hdec : DecSound dec) {S : Spec} {decls : List SumDecl} {c : Img} {D : DomT}
    (h : S.declsOk I dec decls c D = true) {e} (he : e ∈ S.endsJ I dec c D) {ρ : Env}
    (hP : e.2.1.Holds ρ) (hF : ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ) : ∀ d ∈ decls, d.Fact ρ :=
  fun d hd => SumDecl.ok_sound hdec (List.all_eq_true.1 (List.all_eq_true.1 h e he) d hd) hP hF

/-- **The certificate, sound**: two nests started at their first head visits on the same memory
    reach their exits with memories equal outside the zone. -/
theorem ReorderCert.sound {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT}
    {dec : Path → Tm → Option Bool} (hI : Sym M I) (hdec : DecSound dec) {R : ReorderCert}
    {cL cR : Img} {DL DR : DomT} (hck : R.check I dec cL DL cR DR = true) (hlk : R.LinksOk I)
    (hcc : CallsOk M I.ra (R.left.cfg I cL DL) ∧ CallsOk M I.ra (R.right.cfg I cR DR))
    (w0 : Nat → Word) {NL NR : Nat} (hNL : 0 < NL) (hNR : 0 < NR)
    {u0 v0 sfL sfR : M.S} {nL nR : Nat}
    (hiL : R.left.Inv M I w0 NL 0 u0) (hiR : R.right.Inv M I w0 NR 0 v0)
    (runL : Core.Run.N (M.step cL) (M.inD DL) nL u0 sfL)
    (runR : Core.Run.N (M.step cR) (M.inD DR) nR v0 sfR)
    (h0 : ∀ x, ¬ R.left.Z I w0 x → M.mem u0 x = M.mem v0 x) :
    ∃ uE vE, R.left.Exit M I w0 uE ∧ R.right.Exit M I w0 vE ∧ Core.Steps (M.step cL) (M.inD DL) u0 uE ∧
      Core.Steps (M.step cR) (M.inD DR) v0 vE ∧
      (∀ x, ¬ R.left.Z I w0 x → M.mem uE x = M.mem vE x) ∧
      (∃ m, m < nL ∧ Core.Run.N (M.step cL) (M.inD DL) m uE sfL) ∧
      (∃ m, m < nR ∧ Core.Run.N (M.step cR) (M.inD DR) m vE sfR) ∧
      (∀ x, ¬ (x - R.out.W (env0 w0)).toNat < (R.len.W (env0 w0)).toNat → ¬ R.left.WZ I w0 x →
        M.mem uE x = M.mem u0 x) ∧
      (∀ x, ¬ (x - R.out.W (env0 w0)).toNat < (R.len.W (env0 w0)).toNat → ¬ R.right.WZ I w0 x →
        M.mem vE x = M.mem v0 x) := by
  unfold ReorderCert.check ReorderCert.checkWith at hck
  simp only [Bool.and_eq_true, beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcL, hvL⟩, hcR⟩, hvR⟩, hz⟩, hzh⟩, hdL⟩, hdR⟩, hp⟩ := hck
  have hd := decLem_sound (ls := R.hints) hdec
  refine reorder_full hI hd hcL hvL hcR hvR hcc.1 hcc.2 hz hzh hp ?_ w0 hNL hNR hiL hiR runL runR h0
  intro ρa ρb eL heL eR heR hu hw hFa hFb hPL hPR hJL hJR hBL hBR hm l hl
  exact hlk ρa ρb hu hw hFa hFb hm (declsOk_facts hd hdL heL hPL hJL)
    (declsOk_facts hd hdR heR hPR hJR) hBL hBR l hl

end NoCompiler.Rel.Reorder
