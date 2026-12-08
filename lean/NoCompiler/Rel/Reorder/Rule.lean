import NoCompiler.Rel.Reorder.Core
import NoCompiler.Rel.Reorder.Cover
import NoCompiler.Rel.Reorder.Nest

/-!
**The reorder rule** (one theorem, any machine). Two loop nests, each run cut at its unit head into
visits of ranks `0 … N−1` (`nest_trace`). Per side:

* a visit's cells are a duplicate-free list of `k` addresses (`addrs u`, from the cut's terms);
* visits of different ranks have disjoint cells (the checker's injectivity query);
* cells lie in the out region `[out, out + len)`, `N·k = len`, and outside the zone;
* a segment writes only its visit's cells and the zone (`unitWrites`).

The per-cell hypothesis (`hcell`, the per-cell certificate): from a left and a right visit whose
memories agree outside out ∪ zone and at a shared cell `x`, the two segments leave the same byte
at `x`. Then the two nests end with memories that agree outside the zone, whatever their orders
(`reorder_sound`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler

/-- One side of the rule. -/
structure Side (σ B : Type) where
  step : σ → σ → Prop
  inD : σ → Prop
  mem : σ → BitVec 64 → B
  Inv : Nat → σ → Prop
  /-- The segment from a visit to the next visit (or the exit). -/
  Seg : Nat → σ → σ → Prop
  Exit : σ → Prop
  N : Nat
  k : Nat
  addrs : σ → List (BitVec 64)

namespace Side
variable {σ B : Type} (S : Side σ B)

/-- What the checker establishes for one side, given the out region and the zone. -/
structure Ok (out : BitVec 64) (len : Nat) (Z : BitVec 64 → Prop) : Prop where
  seg_step : ∀ k u n sf, S.Inv k u → k < S.N → Core.Run.N S.step S.inD n u sf →
    ∃ u' m, m < n ∧ Core.Run.N S.step S.inD m u' sf ∧ Core.Steps S.step S.inD u u' ∧
      S.Seg k u u' ∧ (k + 1 < S.N → S.Inv (k + 1) u') ∧ (k + 1 = S.N → S.Exit u')
  writes : ∀ k u u', S.Inv k u → S.Seg k u u' → ∀ x, x ∉ S.addrs u → ¬ Z x → S.mem u' x = S.mem u x
  nodup : ∀ k u, S.Inv k u → (S.addrs u).Nodup
  length : ∀ k u, S.Inv k u → (S.addrs u).length = S.k
  inj : ∀ i j u v, i ≠ j → S.Inv i u → S.Inv j v → ∀ x, x ∈ S.addrs u → x ∉ S.addrs v
  inside : ∀ k u, S.Inv k u → ∀ x ∈ S.addrs u, (x - out).toNat < len
  notZ : ∀ k u, S.Inv k u → ∀ x ∈ S.addrs u, ¬ Z x
  count : S.N * S.k = len

end Side

theorem flat_nodup {σ : Type} (addrs : σ → List (BitVec 64)) (us : Nat → σ) (n : Nat)
    (hnd : ∀ i, i < n → (addrs (us i)).Nodup)
    (hinj : ∀ i j, i < n → j < n → i ≠ j → ∀ x, x ∈ addrs (us i) → x ∉ addrs (us j)) :
    ∀ m, m ≤ n → ((List.range m).flatMap fun i => addrs (us i)).Nodup := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine List.nodup_append.2 ⟨ih (by omega), hnd m (by omega), ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨i, hi, hai⟩ := List.mem_flatMap.1 ha
    have hi' := List.mem_range.1 hi
    exact hinj i m (by omega) (by omega) (by omega) a hai hb

theorem flat_length {σ : Type} (addrs : σ → List (BitVec 64)) (us : Nat → σ) (k : Nat) :
    ∀ m, (∀ i, i < m → (addrs (us i)).length = k) →
      ((List.range m).flatMap fun i => addrs (us i)).length = m * k := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro h
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (fun i hi => h i (by omega)), h m (by omega), Nat.succ_mul]

/-- One side's visits cover the out region. -/
theorem side_cover {σ B : Type} (S : Side σ B) {out : BitVec 64} {len : Nat}
    {Z : BitVec 64 → Prop} (hS : S.Ok out len Z) (us : Nat → σ)
    (hinv : ∀ i, i < S.N → S.Inv i (us i)) (x : BitVec 64) (hx : (x - out).toNat < len) :
    ∃ i, i < S.N ∧ x ∈ S.addrs (us i) := by
  have hmem := cover_word ((List.range S.N).flatMap fun i => S.addrs (us i)) out len
    (flat_nodup S.addrs us S.N (fun i hi => hS.nodup i _ (hinv i hi))
      (fun i j hi hj hij y => hS.inj i j _ _ hij (hinv i hi) (hinv j hj) y) _ (Nat.le_refl _))
    (fun a ha => by
      obtain ⟨i, hi, hai⟩ := List.mem_flatMap.1 ha
      exact hS.inside i _ (hinv i (List.mem_range.1 hi)) a hai)
    (by rw [flat_length S.addrs us S.k _ (fun i hi => hS.length i _ (hinv i hi)), hS.count])
    x hx
  obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.1 hmem
  exact ⟨i, List.mem_range.1 hi, hxi⟩

/-- **The reorder rule, sound.** -/
theorem reorder_sound {σL σR B : Type} (L : Side σL B) (R : Side σR B) {out : BitVec 64}
    {len : Nat} {Z : BitVec 64 → Prop} (hL : L.Ok out len Z) (hR : R.Ok out len Z)
    (hNL : 0 < L.N) (hNR : 0 < R.N)
    {u0 : σL} {v0 : σR} {sfL : σL} {sfR : σR} {nL nR : Nat}
    (hiL : L.Inv 0 u0) (hiR : R.Inv 0 v0)
    (runL : Core.Run.N L.step L.inD nL u0 sfL) (runR : Core.Run.N R.step R.inD nR v0 sfR)
    (h0 : ∀ x, ¬ Z x → L.mem u0 x = R.mem v0 x)
    (hcell : ∀ i j u u' v v' x, L.Inv i u → R.Inv j v → L.Seg i u u' → R.Seg j v v' →
      x ∈ L.addrs u → x ∈ R.addrs v →
      (∀ y, ¬ (y - out).toNat < len → ¬ Z y → L.mem u y = R.mem v y) →
      L.mem u x = R.mem v x → L.mem u' x = R.mem v' x) :
    ∃ uE vE, L.Exit uE ∧ R.Exit vE ∧ Core.Steps L.step L.inD u0 uE ∧
      Core.Steps R.step R.inD v0 vE ∧ (∀ x, ¬ Z x → L.mem uE x = R.mem vE x) ∧
      (∃ m, m < nL ∧ Core.Run.N L.step L.inD m uE sfL) ∧
      (∃ m, m < nR ∧ Core.Run.N R.step R.inD m vE sfR) ∧
      (∀ F : σL → σL → Prop, (∀ a, F a a) → (∀ a b c, F a b → F b c → F a c) →
        (∀ k u u', L.Inv k u → L.Seg k u u' → F u u') → F u0 uE) ∧
      (∀ F : σR → σR → Prop, (∀ a, F a a) → (∀ a b c, F a b → F b c → F a c) →
        (∀ k u u', R.Inv k u → R.Seg k u u' → F u u') → F v0 vE) := by
  obtain ⟨usL, hu0, hEL, hallL, mEL, hmEL, hrunEL⟩ := nest_trace (N := L.N) (Inv := L.Inv) (Seg := L.Seg)
    (Exit := L.Exit) (fun k u n => hL.seg_step k u n sfL) _ 0 u0 nL rfl hiL hNL runL
  obtain ⟨usR, hv0, hER, hallR, mER, hmER, hrunER⟩ := nest_trace (N := R.N) (Inv := R.Inv) (Seg := R.Seg)
    (Exit := R.Exit) (fun k u n => hR.seg_step k u n sfR) _ 0 v0 nR rfl hiR hNR runR
  have stepsL : ∀ n, n ≤ L.N → Core.Steps L.step L.inD (usL 0) (usL n) := by
    intro n hn
    induction n with
    | zero => exact .refl _
    | succ n ih => exact (ih (by omega)).trans (hallL n (by omega) (by omega)).2.2
  have stepsR : ∀ n, n ≤ R.N → Core.Steps R.step R.inD (usR 0) (usR n) := by
    intro n hn
    induction n with
    | zero => exact .refl _
    | succ n ih => exact (ih (by omega)).trans (hallR n (by omega) (by omega)).2.2
  refine ⟨usL L.N, usR R.N, hEL, hER, hu0 ▸ stepsL _ (Nat.le_refl _),
    hv0 ▸ stepsR _ (Nat.le_refl _), ?_, ⟨mEL, hmEL, hrunEL⟩, ⟨mER, hmER, hrunER⟩, ?_, ?_⟩
  rotate_left
  · intro F hr ht hs
    have : ∀ n, n ≤ L.N → F (usL 0) (usL n) := by
      intro n hn
      induction n with
      | zero => exact hr _
      | succ n ih =>
        have h := hallL n (by omega) (by omega)
        exact ht _ _ _ (ih (by omega)) (hs n _ _ h.1 h.2.1)
    exact hu0 ▸ this _ (Nat.le_refl _)
  · intro F hr ht hs
    have : ∀ n, n ≤ R.N → F (usR 0) (usR n) := by
      intro n hn
      induction n with
      | zero => exact hr _
      | succ n ih =>
        have h := hallR n (by omega) (by omega)
        exact ht _ _ _ (ih (by omega)) (hs n _ _ h.1 h.2.1)
    exact hv0 ▸ this _ (Nat.le_refl _)
  have invL : ∀ i, i < L.N → L.Inv i (usL i) := fun i hi => (hallL i (Nat.zero_le _) hi).1
  have invR : ∀ i, i < R.N → R.Inv i (usR i) := fun i hi => (hallR i (Nat.zero_le _) hi).1
  let cL : Nat → BitVec 64 → Prop := fun i x => i < L.N ∧ x ∈ L.addrs (usL i)
  let cR : Nat → BitVec 64 → Prop := fun i x => i < R.N ∧ x ∈ R.addrs (usR i)
  have hwL : TraceWrites cL Z (List.range L.N) (fun i => L.mem (usL i)) := by
    intro i hi x hx hz
    simp only [List.length_range] at hi
    simp only [List.getElem_range, cL] at hx
    have := hallL i (Nat.zero_le _) hi
    exact hL.writes i _ _ this.1 this.2.1 x (fun h => hx ⟨hi, h⟩) hz
  have hwR : TraceWrites cR Z (List.range R.N) (fun i => R.mem (usR i)) := by
    intro i hi x hx hz
    simp only [List.length_range] at hi
    simp only [List.getElem_range, cR] at hx
    have := hallR i (Nat.zero_le _) hi
    exact hR.writes i _ _ this.1 this.2.1 x (fun h => hx ⟨hi, h⟩) hz
  have hdL : Disjoint cL := fun i j hij x hi hj =>
    hL.inj i j _ _ hij (invL i hi.1) (invL j hj.1) x hi.2 hj.2
  have hdR : Disjoint cR := fun i j hij x hi hj =>
    hR.inj i j _ _ hij (invR i hi.1) (invR j hj.1) x hi.2 hj.2
  have key := trace_agree (Out := fun y => (y - out).toNat < len) (Z := Z) hwL hwR hdL hdR
    List.nodup_range List.nodup_range
    (fun i x h => hL.inside i _ (invL i h.1) x h.2) (fun i x h => hR.inside i _ (invR i h.1) x h.2)
    (fun i x h => hL.notZ i _ (invL i h.1) x h.2) (fun i x h => hR.notZ i _ (invR i h.1) x h.2)
    (fun y hy => by simp only [hu0, hv0]; exact h0 y hy)
    (fun x hx => by
      obtain ⟨i, hi, hxi⟩ := side_cover L hL usL invL x hx
      exact ⟨i, by simpa using hi, by simp only [List.getElem_range, cL]; exact ⟨hi, hxi⟩⟩)
    (fun x hx => by
      obtain ⟨i, hi, hxi⟩ := side_cover R hR usR invR x hx
      exact ⟨i, by simpa using hi, by simp only [List.getElem_range, cR]; exact ⟨hi, hxi⟩⟩)
    (fun i hi j hj x hxi hxj hag hx0 hy0 => by
      simp only [List.getElem_range, cL, cR] at hxi hxj
      simp only [List.length_range] at hi hj
      refine hcell i j _ _ _ _ x (invL i hi) (invR j hj) (hallL i (Nat.zero_le _) hi).2.1
        (hallR j (Nat.zero_le _) hj).2.1 hxi.2 hxj.2 (fun y hy hz => ?_) (hx0.trans hy0.symm)
      obtain ⟨a, b⟩ := hag y hy hz
      exact a.trans b.symm)
  intro x hz
  simpa using key x hz

end NoCompiler.Rel.Reorder
