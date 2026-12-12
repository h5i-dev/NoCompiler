/-
Reordering independent loop iterations: the memory-level core (docs/implementation/relational-checker.md,
"Reordering loop iterations").

A loop nest runs units, one per key, in some order. Unit `k` changes memory by `eff k` and

* writes only its own cells `cells k` and a scratch zone `Z` (`Writes`);
* computes its cells from bytes outside every unit's cells and outside `Z` (`Reads`);

and the units' cell sets are pairwise disjoint (`Disjoint`). Then, whatever the order (a list of
keys without repetition), each cell ends with the byte its unit computes from the initial memory,
and every other byte outside `Z` is unchanged (`runUnits_cell`, `runUnits_other`). Two nests
whose units compute the same byte for every cell therefore end in memories that agree outside
`Z` (`runUnits_agree`), even when they visit the cells in different orders and in groups of
different sizes.
-/
namespace NoCompiler.Rel.Reorder

variable {A B κ : Type}

/-- The memory after running the units of `ks` in order. -/
def runUnits (eff : κ → (A → B) → (A → B)) (m : A → B) (ks : List κ) : A → B :=
  ks.foldl (fun m k => eff k m) m

/-- Unit `k` changes only its cells and the zone. -/
def Writes (eff : κ → (A → B) → (A → B)) (cells : κ → A → Prop) (Z : A → Prop) : Prop :=
  ∀ k m x, ¬ cells k x → ¬ Z x → eff k m x = m x

/-- Unit `k`'s cells depend only on the bytes outside every unit's cells (`Out`) and outside the
    zone. -/
def Reads (eff : κ → (A → B) → (A → B)) (cells : κ → A → Prop) (Out Z : A → Prop) : Prop :=
  ∀ k m m', (∀ x, ¬ Out x → ¬ Z x → m x = m' x) → ∀ x, cells k x → eff k m x = eff k m' x

/-- Distinct keys have disjoint cells. -/
def Disjoint (cells : κ → A → Prop) : Prop :=
  ∀ k k', k ≠ k' → ∀ x, cells k x → ¬ cells k' x

section
variable {eff : κ → (A → B) → (A → B)} {cells : κ → A → Prop} {Out Z : A → Prop}

/-- Outside the cells of the keys run and outside the zone, nothing changes. -/
theorem runUnits_other (hw : Writes eff cells Z) :
    ∀ (ks : List κ) (m : A → B) (x : A), (∀ k ∈ ks, ¬ cells k x) → ¬ Z x →
      runUnits eff m ks x = m x
  | [], _, _, _, _ => rfl
  | k :: ks, m, x, hx, hz => by
    simp only [runUnits, List.foldl_cons]
    rw [show ks.foldl (fun m k => eff k m) (eff k m) = runUnits eff (eff k m) ks from rfl,
      runUnits_other hw ks (eff k m) x (fun k' hk' => hx k' (List.mem_cons_of_mem _ hk')) hz]
    exact hw k m x (hx k (List.mem_cons_self ..)) hz

/-- **Each cell** ends with the byte its unit computes from the initial memory: the units before
    it touch neither its cell nor what it reads (they write their own cells and the zone), the
    units after it do not touch its cell. -/
theorem runUnits_cell (hw : Writes eff cells Z) (hr : Reads eff cells Out Z)
    (hd : Disjoint cells) (hout : ∀ k x, cells k x → Out x) (hzc : ∀ k x, cells k x → ¬ Z x) :
    ∀ (ks : List κ) (m : A → B), ks.Nodup → ∀ k ∈ ks, ∀ x, cells k x →
      runUnits eff m ks x = eff k m x
  | [], _, _, _, hk, _, _ => absurd hk List.not_mem_nil
  | k₀ :: ks, m, hnd, k, hk, x, hx => by
    obtain ⟨hk₀, hnd⟩ := List.nodup_cons.1 hnd
    show runUnits eff (eff k₀ m) ks x = eff k m x
    rcases List.mem_cons.1 hk with rfl | hk
    · -- the cell's own unit runs first; the later ones (other keys) leave it
      exact runUnits_other hw ks _ x
        (fun k' hk' => hd k k' (fun h => hk₀ (h ▸ hk')) x hx) (hzc k x hx)
    · -- an earlier unit: it changes neither this cell nor what this cell's unit reads
      rw [runUnits_cell hw hr hd hout hzc ks (eff k₀ m) hnd k hk x hx]
      refine hr k (eff k₀ m) m (fun y hy hz => ?_) x hx
      by_cases hc : cells k₀ y
      · exact absurd (hout k₀ y hc) hy
      · exact hw k₀ m y hc hz

/-- The memory after the nest: each cell its unit's byte from the initial memory, every other
    byte outside the zone as it was. -/
theorem runUnits_spec (hw : Writes eff cells Z) (hr : Reads eff cells Out Z)
    (hd : Disjoint cells) (hout : ∀ k x, cells k x → Out x) (hzc : ∀ k x, cells k x → ¬ Z x)
    (ks : List κ) (hnd : ks.Nodup) (m : A → B) (x : A) (hz : ¬ Z x) :
    (∃ k ∈ ks, cells k x ∧ runUnits eff m ks x = eff k m x) ∨
      ((∀ k ∈ ks, ¬ cells k x) ∧ runUnits eff m ks x = m x) := by
  by_cases h : ∃ k ∈ ks, cells k x
  · obtain ⟨k, hk, hx⟩ := h
    exact .inl ⟨k, hk, hx, runUnits_cell hw hr hd hout hzc ks m hnd k hk x hx⟩
  · have h' : ∀ k ∈ ks, ¬ cells k x := fun k hk hx => h ⟨k, hk, hx⟩
    exact .inr ⟨h', runUnits_other hw ks m x h' hz⟩

end

/-- **Two nests.** The left units (keys `κ`) and the right ones (keys `μ`) write cells of the same
    out region; every byte of the region is the cell of exactly one left key run and one right
    key run, and the two units compute the same byte there. Then the two final memories agree
    outside the zone, whatever the two orders. -/
theorem runUnits_agree {μ : Type} {effL : κ → (A → B) → (A → B)} {effR : μ → (A → B) → (A → B)}
    {cellsL : κ → A → Prop} {cellsR : μ → A → Prop} {Out Z : A → Prop}
    (hwL : Writes effL cellsL Z) (hrL : Reads effL cellsL Out Z) (hdL : Disjoint cellsL)
    (hwR : Writes effR cellsR Z) (hrR : Reads effR cellsR Out Z) (hdR : Disjoint cellsR)
    (houtL : ∀ k x, cellsL k x → Out x) (houtR : ∀ k x, cellsR k x → Out x)
    (hzL : ∀ k x, cellsL k x → ¬ Z x) (hzR : ∀ k x, cellsR k x → ¬ Z x)
    (ksL : List κ) (ksR : List μ) (hndL : ksL.Nodup) (hndR : ksR.Nodup)
    -- every out byte is covered on both sides
    (hcovL : ∀ x, Out x → ∃ k ∈ ksL, cellsL k x) (hcovR : ∀ x, Out x → ∃ k ∈ ksR, cellsR k x)
    (m : A → B)
    -- the per-cell comparison
    (hcell : ∀ k ∈ ksL, ∀ j ∈ ksR, ∀ x, cellsL k x → cellsR j x → effL k m x = effR j m x) :
    ∀ x, ¬ Z x → runUnits effL m ksL x = runUnits effR m ksR x := by
  intro x hz
  by_cases ho : Out x
  · obtain ⟨k, hk, hxk⟩ := hcovL x ho
    obtain ⟨j, hj, hxj⟩ := hcovR x ho
    rw [runUnits_cell hwL hrL hdL houtL hzL ksL m hndL k hk x hxk,
      runUnits_cell hwR hrR hdR houtR hzR ksR m hndR j hj x hxj]
    exact hcell k hk j hj x hxk hxj
  · rw [runUnits_other hwL ksL m x (fun k _ h => ho (houtL k x h)) hz,
      runUnits_other hwR ksR m x (fun k _ h => ho (houtR k x h)) hz]

/-! ## Traces of memories

The form the machine-level bridge uses: one side runs its units in order, unit `i` (key
`ks[i]`) taking memory `ms[i]` to `ms[i+1]`. No effect function: what a unit computes is related
to the other side's unit by the per-cell hypothesis, which sees the memories at both units' starts
(equal to the initial memory outside the out region and the zone, and at the cell). -/

section Trace
variable {cells : κ → A → Prop} {Out Z : A → Prop}

/-- Unit `i` changes only its own cells and the zone. -/
def TraceWrites (cells : κ → A → Prop) (Z : A → Prop) (ks : List κ) (ms : Nat → A → B) : Prop :=
  ∀ i (h : i < ks.length) x, ¬ cells (ks[i]'h) x → ¬ Z x → ms (i + 1) x = ms i x

theorem trace_other (hw : TraceWrites cells Z ks ms) (x : A) (hz : ¬ Z x) :
    ∀ n, n ≤ ks.length → (∀ i (h : i < ks.length), i < n → ¬ cells (ks[i]'h) x) → ms n x = ms 0 x
  | 0, _, _ => rfl
  | n + 1, hn, hx => by
    rw [hw n (by omega) x (hx n (by omega) (by omega)) hz]
    exact trace_other hw x hz n (by omega) (fun i h hi => hx i h (by omega))

/-- Before its unit, a cell holds its initial byte; after it, the unit's byte stays. -/
theorem trace_cell (hw : TraceWrites cells Z ks ms) (hd : Disjoint cells) (hnd : ks.Nodup)
    (hzc : ∀ k x, cells k x → ¬ Z x) (i : Nat) (hi : i < ks.length) (x : A)
    (hx : cells (ks[i]'hi) x) :
    ms i x = ms 0 x ∧ ms ks.length x = ms (i + 1) x := by
  have hne : ∀ j (hj : j < ks.length), j ≠ i → ¬ cells (ks[j]'hj) x := fun j hj hji hc =>
    hd _ _ (fun h => hji ((List.Nodup.getElem_inj hnd).mp h)) x hc hx
  refine ⟨trace_other hw x (hzc _ x hx) i (by omega) fun j hj hji => hne j hj (by omega), ?_⟩
  -- after unit `i`, the later units leave the cell
  have : ∀ n, i + 1 ≤ n → n ≤ ks.length → ms n x = ms (i + 1) x := by
    intro n h1 h2
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_ge (i + 1) (n + 1) with h | h
      · rw [hw n (by omega) x (hne n (by omega) (by omega)) (hzc _ x hx), ih (by omega) (by omega)]
      · have : n = i := by omega
        subst this; rfl
  exact this _ (by omega) (Nat.le_refl _)

/-- At a unit's start, the memory is the initial one outside the cells (and the zone). -/
theorem trace_start (hw : TraceWrites cells Z ks ms) (hout : ∀ k x, cells k x → Out x)
    (i : Nat) (hi : i ≤ ks.length) (x : A) (ho : ¬ Out x) (hz : ¬ Z x) : ms i x = ms 0 x :=
  trace_other hw x hz i hi fun _ _ _ hc => ho (hout _ x hc)

/-- **Two traces.** Both start from `m`; every out byte is the cell of one left unit and one right
    unit; the units write only their cells and the zone, cells are disjoint and inside the out
    region. If the two units of a cell leave the same byte there whenever their start memories are
    the initial one outside out ∪ zone and at the cell (`hcell`), the two final memories agree
    outside the zone. -/
theorem trace_agree {μ : Type} {cellsL : κ → A → Prop} {cellsR : μ → A → Prop}
    {ksL : List κ} {ksR : List μ} {mL mR : Nat → A → B}
    (hwL : TraceWrites cellsL Z ksL mL) (hwR : TraceWrites cellsR Z ksR mR)
    (hdL : Disjoint cellsL) (hdR : Disjoint cellsR) (hndL : ksL.Nodup) (hndR : ksR.Nodup)
    (houtL : ∀ k x, cellsL k x → Out x) (houtR : ∀ k x, cellsR k x → Out x)
    (hzL : ∀ k x, cellsL k x → ¬ Z x) (hzR : ∀ k x, cellsR k x → ¬ Z x)
    (h0 : ∀ y, ¬ Z y → mL 0 y = mR 0 y)
    (hcovL : ∀ x, Out x → ∃ i, ∃ h : i < ksL.length, cellsL (ksL[i]'h) x)
    (hcovR : ∀ x, Out x → ∃ j, ∃ h : j < ksR.length, cellsR (ksR[j]'h) x)
    (hcell : ∀ i (hi : i < ksL.length) j (hj : j < ksR.length) x,
      cellsL (ksL[i]'hi) x → cellsR (ksR[j]'hj) x →
      (∀ y, ¬ Out y → ¬ Z y → mL i y = mL 0 y ∧ mR j y = mL 0 y) →
      mL i x = mL 0 x → mR j x = mL 0 x →
      mL (i + 1) x = mR (j + 1) x) :
    ∀ x, ¬ Z x → mL ksL.length x = mR ksR.length x := by
  intro x hz
  by_cases ho : Out x
  · obtain ⟨i, hi, hxi⟩ := hcovL x ho
    obtain ⟨j, hj, hxj⟩ := hcovR x ho
    obtain ⟨hL0, hLf⟩ := trace_cell hwL hdL hndL hzL i hi x hxi
    obtain ⟨hR0, hRf⟩ := trace_cell hwR hdR hndR hzR j hj x hxj
    rw [hLf, hRf]
    refine hcell i hi j hj x hxi hxj (fun y hy hzy => ⟨?_, ?_⟩) hL0 (by rw [hR0, h0 x hz])
    · exact trace_start hwL houtL i (by omega) y hy hzy
    · rw [trace_start hwR houtR j (by omega) y hy hzy, h0 y hzy]
  · rw [trace_start hwL houtL _ (Nat.le_refl _) x ho hz,
      trace_start hwR houtR _ (Nat.le_refl _) x ho hz, h0 x hz]

end Trace

end NoCompiler.Rel.Reorder
