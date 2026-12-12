/-! # ConvPerChannel: the loop interchange

The original writes the output pixel by pixel (each pixel: every channel), the candidate channel
pair by channel pair (each pair: every pixel, both lanes). When each cell `(p, oc)` gets a value
that depends only on `(p, oc)` and the cells' addresses are pairwise distinct, both orders leave
the same memory (`swap_eq`): what a list of such stores leaves at an address depends only on which
cells it holds (`run_at`). Generic over the memory's address and value types.
-/

namespace Person.Conv.Arithmetic.Swap

variable {α β : Type} [DecidableEq α]

/-- One store. -/
def upd (M : α → β) (a : α) (v : β) : α → β := fun x => if x = a then v else M x

/-- A list of stores, in order. -/
def run (M : α → β) (l : List (α × β)) : α → β := l.foldl (fun M s => upd M s.1 s.2) M

/-- What a list of stores leaves at `x`, when each cell `c` gets `val c` and `cell` is injective on
the list: some cell's value, or the old byte if no cell is at `x`. -/
theorem run_at (cell : Nat × Nat → α) (val : Nat × Nat → β) :
    ∀ (l : List (Nat × Nat)) (M : α → β),
      (∀ c ∈ l, ∀ c' ∈ l, cell c = cell c' → c = c') → ∀ x,
      (∃ c ∈ l, cell c = x ∧ run M (l.map fun c => (cell c, val c)) x = val c) ∨
        ((∀ c ∈ l, cell c ≠ x) ∧ run M (l.map fun c => (cell c, val c)) x = M x)
  | [], M, _, x => .inr ⟨by simp, rfl⟩
  | c :: l, M, hinj, x => by
    have hl : ∀ c ∈ l, ∀ c' ∈ l, cell c = cell c' → c = c' := fun a ha b hb =>
      hinj a (.tail _ ha) b (.tail _ hb)
    have hrun : run M ((c :: l).map fun c => (cell c, val c)) =
        run (upd M (cell c) (val c)) (l.map fun c => (cell c, val c)) := rfl
    rw [hrun]
    rcases run_at cell val l (upd M (cell c) (val c)) hl x with ⟨c', hc', hx, hv⟩ | ⟨hno, hv⟩
    · exact .inl ⟨c', .tail _ hc', hx, hv⟩
    · by_cases hx : cell c = x
      · refine .inl ⟨c, .head _, hx, ?_⟩
        rw [hv]; simp [upd, hx]
      · refine .inr ⟨?_, ?_⟩
        · intro c' hc'; rcases List.mem_cons.mp hc' with rfl | h
          · exact hx
          · exact hno c' h
        · rw [hv]; simp [upd, Ne.symm hx]

/-- Two lists of the same cells leave the same memory, whatever their order. -/
theorem run_same (cell : Nat × Nat → α) (val : Nat × Nat → β) {l l' : List (Nat × Nat)}
    (hmem : ∀ c, c ∈ l ↔ c ∈ l') (hinj : ∀ c ∈ l, ∀ c' ∈ l, cell c = cell c' → c = c')
    (M : α → β) :
    run M (l.map fun c => (cell c, val c)) = run M (l'.map fun c => (cell c, val c)) := by
  have hinj' : ∀ c ∈ l', ∀ c' ∈ l', cell c = cell c' → c = c' := fun a ha b hb =>
    hinj a ((hmem a).mpr ha) b ((hmem b).mpr hb)
  funext x
  rcases run_at cell val l M hinj x with ⟨c, hc, hx, hv⟩ | ⟨hno, hv⟩ <;>
    rcases run_at cell val l' M hinj' x with ⟨c', hc', hx', hv'⟩ | ⟨hno', hv'⟩
  · rw [hv, hv', hinj c hc c' ((hmem c').mpr hc') (hx.trans hx'.symm)]
  · exact absurd hx (hno' c ((hmem c).mp hc))
  · exact absurd hx' (hno c' ((hmem c').mpr hc'))
  · rw [hv, hv']

/-- The original's order: pixel-major. -/
def origOrder (P D : Nat) : List (Nat × Nat) :=
  (List.range P).flatMap fun p => (List.range D).map fun oc => (p, oc)

/-- The candidate's order: channel pairs, then pixels, then the two lanes. -/
def candOrder (P D : Nat) : List (Nat × Nat) :=
  (List.range (D / 2)).flatMap fun j => (List.range P).flatMap fun p => [(p, 2 * j), (p, 2 * j + 1)]

theorem mem_orig {P D : Nat} {c : Nat × Nat} : c ∈ origOrder P D ↔ c.1 < P ∧ c.2 < D := by
  obtain ⟨p, oc⟩ := c; simp [origOrder]

theorem mem_cand {P D : Nat} (hD : D % 2 = 0) {c : Nat × Nat} :
    c ∈ candOrder P D ↔ c.1 < P ∧ c.2 < D := by
  obtain ⟨p, oc⟩ := c
  simp only [candOrder, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨j, hj, p', hp', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> omega
  · rintro ⟨hp, hoc⟩
    exact ⟨oc / 2, by omega, p, hp, by omega⟩

/-- The interchange: with cell addresses injective on the output, the two orders of stores
give the same memory. -/
theorem swap_eq (P D : Nat) (hD : D % 2 = 0) (cell : Nat × Nat → α) (val : Nat × Nat → β)
    (hcell : ∀ c ∈ origOrder P D, ∀ c' ∈ origOrder P D, cell c = cell c' → c = c') (M : α → β) :
    run M ((candOrder P D).map fun c => (cell c, val c)) =
      run M ((origOrder P D).map fun c => (cell c, val c)) :=
  have hmem : ∀ c, c ∈ candOrder P D ↔ c ∈ origOrder P D := fun c => by
    rw [mem_cand hD, mem_orig]
  run_same cell val hmem
    (fun c hc c' hc' => hcell c ((hmem c).mp hc) c' ((hmem c').mp hc')) M

end Person.Conv.Arithmetic.Swap
