import NoCompiler.Rel.Reorder.Rule

/-!
# A level's summary: what one side's nest leaves in its out region

One side of the reorder rule (`Side`, `Side.Ok`: visits of ranks `0 … N−1`, each writing its own
cells, cells of different visits apart, all the out region covered) plus a closed form `V` of each
out byte: a visit writes `V x` at each of its cells `x` whenever its head memory is the start
memory outside the out region and the write zone `W` (`hval`: the visit reads only inputs, never
an earlier visit's cells or scratch). Then (`level_sound`) the run from rank 0 reaches the exit
with the start memory outside the out region and `W`, and `V x` at every out byte. The order of
the visits plays no part. `level_writes` states the same as `Cells.Writes`.
-/

namespace NoCompiler.Rel.Reorder
open NoCompiler

namespace Side
variable {σ B : Type} (S : Side σ B)

/-- **A level's summary.** -/
theorem level_sound {out : BitVec 64} {len : Nat} {Z W : BitVec 64 → Prop}
    (hS : S.Ok out len Z) (hN : 0 < S.N)
    (hwr : ∀ k u u', S.Inv k u → S.Seg k u u' → ∀ x, x ∉ S.addrs u → ¬ W x → S.mem u' x = S.mem u x)
    (hnW : ∀ k u, S.Inv k u → ∀ x ∈ S.addrs u, ¬ W x)
    (V : BitVec 64 → B) {u0 sf : σ} {n : Nat} (h0 : S.Inv 0 u0)
    (hval : ∀ k u u', S.Inv k u → S.Seg k u u' →
      (∀ y, ¬ (y - out).toNat < len → ¬ W y → S.mem u y = S.mem u0 y) →
      ∀ x ∈ S.addrs u, S.mem u' x = V x)
    (hrun : Core.Run.N S.step S.inD n u0 sf) :
    ∃ uE, S.Exit uE ∧ Core.Steps S.step S.inD u0 uE ∧
      (∃ m, m < n ∧ Core.Run.N S.step S.inD m uE sf) ∧
      (∀ x, ¬ (x - out).toNat < len → ¬ W x → S.mem uE x = S.mem u0 x) ∧
      ∀ x, (x - out).toNat < len → S.mem uE x = V x := by
  obtain ⟨us, hu0, hE, hall, mE, hmE, hrunE⟩ := nest_trace (N := S.N) (Inv := S.Inv) (Seg := S.Seg)
    (Exit := S.Exit) (fun k u n => hS.seg_step k u n sf) _ 0 u0 n rfl h0 hN hrun
  -- after `j` visits: the start memory outside out ∪ W, the visits' cells written
  have inv : ∀ j, j ≤ S.N →
      (∀ y, ¬ (y - out).toNat < len → ¬ W y → S.mem (us j) y = S.mem u0 y) ∧
      (∀ i, i < j → ∀ x ∈ S.addrs (us i), S.mem (us j) x = V x) ∧
      Core.Steps S.step S.inD u0 (us j) := by
    intro j hj
    induction j with
    | zero => exact ⟨fun y _ _ => by rw [hu0], fun i hi => absurd hi (Nat.not_lt_zero _),
        hu0 ▸ .refl _⟩
    | succ j ih =>
      obtain ⟨ha, hb, hst⟩ := ih (by omega)
      obtain ⟨hI, hseg, hstep⟩ := hall j (Nat.zero_le _) (by omega)
      refine ⟨fun y hy hw => ?_, fun i hi x hx => ?_, hst.trans hstep⟩
      · have : y ∉ S.addrs (us j) := fun h => hy (hS.inside j _ hI y h)
        rw [hwr j _ _ hI hseg y this hw]; exact ha y hy hw
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
        · have hIi := (hall i (Nat.zero_le _) (by omega)).1
          have hxj : x ∉ S.addrs (us j) := hS.inj i j _ _ (by omega) hIi hI x hx
          rw [hwr j _ _ hI hseg x hxj (hnW i _ hIi x hx)]; exact hb i hlt x hx
        · subst heq; exact hval i _ _ hI hseg ha x hx
  obtain ⟨ha, hb, hst⟩ := inv S.N (Nat.le_refl _)
  refine ⟨us S.N, hE, hst, ⟨mE, hmE, hrunE⟩, ha, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := side_cover S hS us (fun i hi => (hall i (Nat.zero_le _) hi).1) x hx
  exact hb i hi x hxi

end Side

end NoCompiler.Rel.Reorder
