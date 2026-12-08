import NoCompiler.Rel.Reorder.Cert

/-!
# A prelude before a nest's first head visit

The first head visit of a nest may need code before it to set up what the head invariant says,
with loops of its own: on the candidate side of person's ConvPerChannel, the first row pair's
packed weights (the head's buffer invariant). A prelude is a `Spec` explored once (with the same
sum and map jumps) from a prelude cut to the nest's head: its `exit` is the head, its exit cut the
head cut with the facts `rank = 0` and `0 < N` (`Spec.headC0`), its exit buffers the head's.
`prelude_head`: from the prelude cut, the run reaches the head with the head invariant at rank 0,
memory unchanged outside the prelude's zone, and the run's rest.
-/

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen

/-- The head cut with the facts `rank = 0` and `0 < N` (over the head's registers). -/
def Spec.headC0 (S : Spec) : Cut :=
  { S.C with facts := S.C.facts ++ [eqT (S.rank.toTm S.start .var) (.lit 0),
      .br .bltu (.lit 0) (S.N.toTm S.start .var)] }

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}

/-- **The prelude, sound**: from the prelude cut, the run reaches the nest's head with the head
    invariant at rank 0 (and some `N > 0`), writing only the prelude's zone. -/
theorem prelude_head (hI : Sym M I) (hdec : DecSound dec) {P S : Spec} {c : Img} {D : DomT}
    (hck : P.check I dec c D = true) (hC : P.exitC = some S.headC0) (hB : P.exitBufs = S.bufs)
    (hcells : P.cells = []) (hwf : S.headC0.wf = true) (hpc : S.C.pcLo = some S.h)
    (hrk : S.rank.regsOk true = true) (hNk : S.N.regsOk true = true)
    (w0 : Nat → Word) {u sf : M.S} {n : Nat} (hinv : P.Inv M I w0 1 0 u)
    (hrun : Core.Run.N (M.step c) (M.inD D) n u sf) :
    ∃ u' m NS, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
      Core.Steps (M.step c) (M.inD D) u u' ∧ (∀ x, ¬ P.Z I w0 x → M.mem u' x = M.mem u x) ∧
      0 < NS ∧ S.Inv M I w0 NS 0 u' := by
  obtain ⟨u', m, hm, hrun', hst, hwr, -, -, hex⟩ :=
    spec_seg hI hdec hck w0 1 0 u n sf hinv (by decide) hrun
  obtain ⟨-, -, hX⟩ := hex rfl
  obtain ⟨ρ, hch, huf, hw, hbufs⟩ := hX _ hC
  have hret : M.retOk (ρ.w I.ra) := by
    obtain ⟨ρp, -, hr, -, hwp, -⟩ := hinv
    rw [hw _ hI.ra_lt, ← hwp _ hI.ra_lt]; exact hr
  -- the head cut (fewer facts)
  have hcS : CutHolds (M := M) I.ra S.C ρ (ρ.w I.ra) u' u' :=
    ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2.1, hch.2.2.2.2.2.2.1,
      hch.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.2.1,
      fun f hf => hch.2.2.2.2.2.2.2.2.2.2 f (List.mem_append_left _ hf)⟩
  have hwfS : S.C.wf = true := by
    simp only [Spec.headC0, Cut.wf, List.all_append, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨hwf.1.1.1.1.1.1.1, hwf.1.1.1.1.1.1.2⟩, hwf.1.1.1.1.1.2⟩, hwf.1.1.1.1.2.1⟩,
      hwf.1.1.1.2⟩, hwf.1.1.2⟩, hwf.1.2⟩, hwf.2⟩
  have hrep : Rep M I.ra (startEnv (M := M) ρ u' u') S.start u' := by
    have := (cutSide_rep (M := M) hwfS hcS rfl).1
    rw [hpc] at this; exact this
  -- the two facts, on the head's registers
  have fact : ∀ f ∈ S.headC0.facts, f.B (startEnv (M := M) ρ u' u') = true := fun f hf => by
    have hn : noHv f = true := by
      simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
      exact hwf.1.1.1.1.2 f hf
    have := hch.2.2.2.2.2.2.2.2.2.2 f hf
    show (f.eval (startEnv (M := M) ρ u' u')).B = true
    rw [show startEnv (M := M) ρ u' u' =
      { ρ with h := fun side r => if side then Gen.regN (M := M) u' r else Gen.regN (M := M) u' r }
      from rfl, noHv_eval _ f hn]
    exact this
  have ev : ∀ a : AExp, a.regsOk true = true →
      (a.toTm S.start .var).W (startEnv (M := M) ρ u' u') = a.eval (M.reg u') (M.mem u') ρ.w :=
    fun a ha => by
      rw [regs_of_rep hrep .var a ha]; rfl
  have f1 := fact _ (List.mem_append_right _ (List.mem_cons_self ..))
  have f2 := fact _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [eqT_B, beq_iff_eq, ev _ hrk] at f1
  have f2' : BitVec.ult 0 (S.N.eval (M.reg u') (M.mem u') ρ.w) = true := by
    have := f2
    show BitVec.ult 0 _ = true
    rw [← ev _ hNk]; exact this
  refine ⟨u', m, (S.N.eval (M.reg u') (M.mem u') ρ.w).toNat, hm, hrun', hst, fun x hz => ?_,
    ?_, ρ, hcS, hret, huf, hw, ?_, rfl, ?_⟩
  · exact hwr x (by simp [Spec.addrs, hcells]) hz
  · simpa [BitVec.ult] using f2'
  · show (S.rank.eval (M.reg u') (M.mem u') ρ.w).toNat = 0
    rw [show S.rank.eval (M.reg u') (M.mem u') ρ.w = 0 from f1]; rfl
  · intro B hBm; exact hbufs B (hB ▸ hBm)

end

end NoCompiler.Rel.Reorder
