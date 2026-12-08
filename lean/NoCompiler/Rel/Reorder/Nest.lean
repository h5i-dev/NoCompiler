import NoCompiler.Core.Equiv

/-!
Head-visit decomposition of a loop nest's run (one side), over any step relation.

The unit head is visited with ranks `k = 0, 1, …` (`Inv k u`: the head cut holds with rank `k`).
From a head visit of rank `k < N`, the run reaches (by one explored segment) a state where the
segment's property `Seg k` holds and which is the next head visit (rank `k + 1`) or, when
`k + 1 = N`, the nest's exit (`seg_step`, the checker's explore with a cut at the head). Then the
whole run is a sequence of visits `us k, …, us N`, segment by segment (`nest_trace`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler

variable {σ : Type} {step : σ → σ → Prop} {inD : σ → Prop} {sf : σ}
  {Inv : Nat → σ → Prop} {Seg : Nat → σ → σ → Prop} {Exit : σ → Prop} {N : Nat}

theorem nest_trace
    (seg_step : ∀ k u n, Inv k u → k < N → Core.Run.N step inD n u sf →
      ∃ u' m, m < n ∧ Core.Run.N step inD m u' sf ∧ Core.Steps step inD u u' ∧ Seg k u u' ∧
        (k + 1 < N → Inv (k + 1) u') ∧ (k + 1 = N → Exit u')) :
    ∀ d k u n, d = N - k → Inv k u → k < N → Core.Run.N step inD n u sf →
      ∃ us : Nat → σ, us k = u ∧ Exit (us N) ∧
        (∀ i, k ≤ i → i < N → Inv i (us i) ∧ Seg i (us i) (us (i + 1)) ∧
          Core.Steps step inD (us i) (us (i + 1))) ∧
        ∃ m, m < n ∧ Core.Run.N step inD m (us N) sf := by
  intro d
  induction d with
  | zero => intro k _ _ hd _ hk _; omega
  | succ d ih =>
    intro k u n hd hinv hk hrun
    obtain ⟨u', m, hmn, hrun', hst, hseg, hnext, hexit⟩ := seg_step k u n hinv hk hrun
    by_cases hlast : k + 1 = N
    · have hNk : N ≠ k := by omega
      refine ⟨fun i => if i = k then u else u', by simp, ?_, ?_, m, by omega, ?_⟩
      · simp only [hNk, ite_false]; exact hexit hlast
      · intro i h1 h2
        have hi : i = k := by omega
        subst hi
        simp only [ite_true, show i + 1 ≠ i by omega, ite_false]
        exact ⟨hinv, hseg, hst⟩
      · simp only [hNk, ite_false]; exact hrun'
    · obtain ⟨us, h0, hE, hall, m', hm', hrunE⟩ :=
        ih (k + 1) u' m (by omega) (hnext (by omega)) (by omega) hrun'
      have hNk : N ≠ k := by omega
      refine ⟨fun i => if i = k then u else us i, by simp, ?_, ?_, m', by omega, ?_⟩
      · simp only [hNk, ite_false]; exact hE
      · intro i h1 h2
        by_cases hi : i = k
        · subst hi
          simp only [ite_true, show i + 1 ≠ i by omega, ite_false, h0]
          exact ⟨hinv, hseg, hst⟩
        · have := hall i (by omega) h2
          simp only [hi, ite_false, show i + 1 ≠ k by omega]
          exact this
      · simp only [hNk, ite_false]; exact hrunE

end NoCompiler.Rel.Reorder
