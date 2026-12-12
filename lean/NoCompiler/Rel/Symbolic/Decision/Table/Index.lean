import NoCompiler.Rel.Symbolic.Decision.Table.Normalized

/-! # Table lookup by bucket

`decLookupLayers` scans every row of a layer for each query; with a few thousand rows that scan
dominates a side check. Here the rows are put in buckets by a shallow key of their claim, and a
query scans only its key's bucket. Soundness does not depend on the key: every row in a bucket is
a row of the table (`Idx.build_mem`). -/

namespace NoCompiler.Rel

/-- A shallow, total key of a term: its constructors to depth `d`. Only spreads the buckets. -/
def Tm.key : Nat → Tm → UInt64
  | 0, _ => 0
  | _ + 1, .var i => mixHash 1 (hash i)
  | _ + 1, .hv s r => mixHash 2 (mixHash (hash s) (hash r))
  | _ + 1, .lit w => mixHash 3 (hash w.toNat)
  | d + 1, .rop _ a b => mixHash 4 (mixHash (Tm.key d a) (Tm.key d b))
  | d + 1, .rwop _ a b => mixHash 5 (mixHash (Tm.key d a) (Tm.key d b))
  | d + 1, .uop _ a => mixHash 6 (Tm.key d a)
  | d + 1, .sh _ a n => mixHash 7 (mixHash (Tm.key d a) (hash n))
  | d + 1, .shw _ a n => mixHash 8 (mixHash (Tm.key d a) (hash n))
  | d + 1, .ld _ m a => mixHash 9 (mixHash (Tm.key d m) (Tm.key d a))
  | d + 1, .uf k a b c => mixHash (mixHash 17 (hash k)) (mixHash (Tm.key d a) (mixHash (Tm.key d b) (Tm.key d c)))
  | d + 1, .b2w c => mixHash 10 (Tm.key d c)
  | _ + 1, .blit b => mixHash 11 (hash b)
  | d + 1, .br _ a b => mixHash 12 (mixHash (Tm.key d a) (Tm.key d b))
  | d + 1, .bnot c => mixHash 13 (Tm.key d c)
  | d + 1, .ite c a b => mixHash 14 (mixHash (Tm.key d c) (mixHash (Tm.key d a) (Tm.key d b)))
  | _ + 1, .mvar j => mixHash 15 (hash j)
  | d + 1, .st w m a v => mixHash (mixHash 16 (hash w)) (mixHash (Tm.key d m) (mixHash (Tm.key d a) (Tm.key d v)))

abbrev Row := Path × Tm × Bool

/-- The bucket count and the buckets. -/
structure Idx where
  n : Nat
  buckets : Array (List Row)

def Idx.slot (n : Nat) (t : Tm) : Nat := (Tm.key 6 t).toNat % n

def Idx.build (rows : List Row) : Idx :=
  let n := rows.length + 1
  { n, buckets := rows.foldl (fun a e => a.modify (Idx.slot n e.2.1) (e :: ·)) (Array.replicate n []) }

def Idx.get (x : Idx) (t : Tm) : List Row := x.buckets.getD (Idx.slot x.n t) []

theorem Idx.fold_mem (rows : List Row) (n : Nat) (a : Array (List Row))
    (ha : ∀ i, ∀ e ∈ a.getD i [], e ∈ rows) (more : List Row) (hm : ∀ e ∈ more, e ∈ rows) :
    ∀ i, ∀ e ∈ (more.foldl (fun a e => a.modify (Idx.slot n e.2.1) (e :: ·)) a).getD i [],
      e ∈ rows := by
  induction more generalizing a with
  | nil => exact ha
  | cons r rest ih =>
    apply ih
    · intro i e he
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify] at he
      split at he
      · rename_i _
        cases h : a[i]? with
        | none => simp [h] at he
        | some l =>
          simp only [h, Option.map_some, Option.getD_some, List.mem_cons] at he
          rcases he with rfl | he
          · exact hm _ List.mem_cons_self
          · exact ha i e (by simp [Array.getD_eq_getD_getElem?, h, he])
      · exact ha i e (by simpa [Array.getD_eq_getD_getElem?] using he)
    · exact fun e he => hm e (List.mem_cons_of_mem _ he)

theorem Idx.build_mem {rows : List Row} {t : Tm} {e : Row} (h : e ∈ (Idx.build rows).get t) :
    e ∈ rows :=
  Idx.fold_mem rows _ _ (fun i e he => by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at he
      split at he <;> simp at he)
    rows (fun _ h => h) _ e h

/-- `lookupWith` over the query's bucket. -/
def lookupIdx (x : Idx) (earlier : Path → Tm → Option Bool) : Path → Tm → Option Bool :=
  fun P t =>
    let q := litOf t
    ((x.get q.1).find? (fun e => e.2.1 == q.1 &&
      e.1.all (fun r => earlier P r.1 == some r.2))).map (fun e => e.2.2 == q.2)

theorem lookupIdx_sound {rows : List Row} {earlier : Path → Tm → Option Bool}
    (ht : TabOk rows) (he : DecSound earlier) : DecSound (lookupIdx (Idx.build rows) earlier) := by
  intro ρ P t b h hP
  unfold lookupIdx at h
  obtain ⟨entry, found, result⟩ := Option.map_eq_some_iff.mp h
  have member := Idx.build_mem (List.mem_of_find?_eq_some found)
  have accepts := List.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at accepts
  have holds := ht entry member ρ (fun r hr => he ρ P r.1 r.2 (accepts.2 r hr) hP)
  rw [litOf_B, ← accepts.1, holds]
  exact result

/-- The rows in the literal form of the path's premises (as `decLookupLayers` uses them). -/
def TabN.lits (tab : TabN) : List Row := tab.map fun e => (e.1.map normLit, normLit e.2)

theorem TabN.lits_ok {tab : TabN} (ht : TabNOk tab) : TabOk tab.lits := by
  intro e he ρ hP
  obtain ⟨original, member, rfl⟩ := List.mem_map.1 he
  exact normLit_B ρ original.2 (ht original member ρ
    (fun q hq => normLit_B' ρ q (hP _ (List.mem_map.2 ⟨q, hq, rfl⟩))))

/-- `decLookupLayers` with each layer's rows in buckets. -/
def decLookupIdx (layers : List TabN) (tab : TabN) : Path → Tm → Option Bool :=
  let earlier := layers.foldl
    (fun d layer => decOr d (lookupIdx (Idx.build layer.lits) d)) Path.lookup
  decOr earlier (lookupIdx (Idx.build tab.lits) earlier)

theorem decLookupIdx_sound {layers : List TabN} {tab : TabN}
    (facts : ∀ layer ∈ layers, TabNOk layer) (ht : TabNOk tab) :
    DecSound (decLookupIdx layers tab) := by
  have layersSound (base : Path → Tm → Option Bool) (hb : DecSound base) :
      DecSound (layers.foldl
        (fun d layer => decOr d (lookupIdx (Idx.build layer.lits) d)) base) := by
    induction layers generalizing base with
    | nil => exact hb
    | cons layer rest ih =>
      exact ih (fun t h => facts t (List.mem_cons_of_mem _ h)) _
        (decOr_sound hb (lookupIdx_sound (TabN.lits_ok (facts layer List.mem_cons_self)) hb))
  have earlier := layersSound Path.lookup lookup_sound
  exact decOr_sound earlier (lookupIdx_sound (TabN.lits_ok ht) earlier)

end NoCompiler.Rel
