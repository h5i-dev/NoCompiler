import NoCompiler.Rel.Symbolic.Sound

/-!
# Two loop nests that write the same cells with the same values

The comparison step of the per-level summaries (each side separately): a loop nest's effect,
outside a zone `Z`, is its entry memory with a set of byte cells written (`Cells.Writes`). One map
level puts its iterations' cells together (`Cells.writes_fold`, cells of different iterations
apart). Two nests that write the same addresses, with equal values wherever their addresses meet
(`link`, the cell equations of `LinksOk`), from memories that agree outside `Z`, end with equal
memory outside `Z` (`Cells.compare`). The order of the writes plays no part: the values are
functions of the index (over the entry state), not of the memory in between.
-/

namespace NoCompiler.Rel.Reorder
open NoCompiler

/-- Indexed byte cells: the index set, each cell's address and value. -/
structure Cells (ι : Type) where
  I : ι → Prop
  addr : ι → Word
  val : ι → Byte

/-- Outside `Z`, `m` is `m0` with the cells written: an address some cell has holds one of its
    cells' values, any other holds `m0`'s byte. -/
def Cells.Writes {ι : Type} (Z : Word → Prop) (C : Cells ι) (m0 m : Word → Byte) : Prop :=
  ∀ x, ¬ Z x → (∃ i, C.I i ∧ C.addr i = x ∧ m x = C.val i) ∨
    ((∀ i, C.I i → C.addr i ≠ x) ∧ m x = m0 x)

/-- The cells of iterations `k < N` of a loop, one family `C k` per iteration. -/
def Cells.sigma {ι : Type} (N : Nat) (C : Nat → Cells ι) : Cells (Nat × ι) where
  I p := p.1 < N ∧ (C p.1).I p.2
  addr p := (C p.1).addr p.2
  val p := (C p.1).val p.2

/-- Writing nothing. -/
theorem Cells.writes_refl {ι : Type} {Z : Word → Prop} {C : Cells ι} (h : ∀ i, ¬ C.I i)
    (m : Word → Byte) : C.Writes Z m m :=
  fun _ _ => .inr ⟨fun i hi => absurd hi (h i), rfl⟩

/-- **One map level.** Iteration `k < N` takes `m k` to `m (k + 1)` writing the cells `C k`;
    cells of different iterations have different addresses. The loop writes all of them. -/
theorem Cells.writes_fold {ι : Type} {Z : Word → Prop} {C : Nat → Cells ι} {m : Nat → Word → Byte}
    (hdisj : ∀ k k' i i', k ≠ k' → (C k).I i → (C k').I i' → (C k).addr i ≠ (C k').addr i') :
    ∀ N, (∀ k, k < N → (C k).Writes Z (m k) (m (k + 1))) → (Cells.sigma N C).Writes Z (m 0) (m N) := by
  intro N
  induction N with
  | zero =>
    intro _ x _
    exact .inr ⟨fun p hp => absurd hp.1 (Nat.not_lt_zero _), rfl⟩
  | succ N ih =>
    intro hk x hx
    have ih' := ih (fun k hlt => hk k (Nat.lt_succ_of_lt hlt)) x hx
    rcases hk N (Nat.lt_succ_self N) x hx with ⟨i, hi, ha, hm⟩ | ⟨hno, hm⟩
    · exact .inl ⟨(N, i), ⟨Nat.lt_succ_self N, hi⟩, ha, hm⟩
    · rcases ih' with ⟨p, ⟨hp1, hp2⟩, ha, hm'⟩ | ⟨hno', hm'⟩
      · exact .inl ⟨p, ⟨Nat.lt_succ_of_lt hp1, hp2⟩, ha, hm.trans hm'⟩
      · refine .inr ⟨fun p hp => ?_, hm.trans hm'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hp.1 with hlt | heq
        · exact hno' p ⟨hlt, hp.2⟩
        · have : p = (N, p.2) := Prod.ext heq rfl
          rw [this]; exact hno p.2 (heq ▸ hp.2)

/-- **The comparison.** Two nests writing cells with the same addresses, equal values where their
    addresses meet, from memories that agree outside `Z`: equal memories outside `Z`. -/
theorem Cells.compare {ι κ : Type} {Z : Word → Prop} {CL : Cells ι} {CR : Cells κ}
    {m0 m0' mL mR : Word → Byte} (hL : CL.Writes Z m0 mL) (hR : CR.Writes Z m0' mR)
    (h0 : ∀ x, ¬ Z x → m0 x = m0' x)
    (covL : ∀ i, CL.I i → ∃ j, CR.I j ∧ CR.addr j = CL.addr i)
    (covR : ∀ j, CR.I j → ∃ i, CL.I i ∧ CL.addr i = CR.addr j)
    (link : ∀ i j, CL.I i → CR.I j → CL.addr i = CR.addr j → CL.val i = CR.val j) :
    ∀ x, ¬ Z x → mL x = mR x := by
  intro x hx
  rcases hL x hx with ⟨i, hi, ha, hm⟩ | ⟨hno, hm⟩
  · rcases hR x hx with ⟨j, hj, hb, hm'⟩ | ⟨hno', _⟩
    · rw [hm, hm']; exact link i j hi hj (ha.trans hb.symm)
    · obtain ⟨j, hj, hb⟩ := covL i hi
      exact absurd (hb.trans ha) (hno' j hj)
  · rcases hR x hx with ⟨j, hj, hb, _⟩ | ⟨_, hm'⟩
    · obtain ⟨i, hi, ha⟩ := covR j hj
      exact absurd (ha.trans hb) (hno i hi)
    · rw [hm, hm']; exact h0 x hx

end NoCompiler.Rel.Reorder
