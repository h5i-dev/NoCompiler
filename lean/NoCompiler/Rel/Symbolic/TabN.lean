import NoCompiler.Rel.Symbolic.Obl
import NoCompiler.Rel.Symbolic.Sound

/-! A table of decisions made outside (an SMT-driven exploration in Rust), in the exploration's
own spelling: each entry's premises and claim are normalised here (`norm`, as the checker's own
literals are), so a term spelled differently but normalising alike is found. Each entry is a
fact proved separately (`TabNOk`: by a checked refutation or by hand). -/
namespace NoCompiler.Rel

/-- An entry: premises (literals), the claim, its value. -/
abbrev TabN := List (Path × Tm × Bool)

def normLit (q : Tm × Bool) : Tm × Bool :=
  let l := litOf (norm q.1); (l.1, if q.2 then l.2 else !l.2)

/-- The entries normalised as the checker spells its literals and queries. -/
def TabN.norm (tab : TabN) : List (Path × Tm × Bool) :=
  tab.map fun e => (e.1.map normLit, Rel.norm e.2.1, e.2.2)

def TabNOk (tab : TabN) : Prop := TabOk tab

theorem normLit_B (ρ : Env) (q : Tm × Bool) (h : q.1.B ρ = q.2) : (normLit q).1.B ρ = (normLit q).2 := by
  have hl := litOf_B ρ (Rel.norm q.1)
  rw [norm_B, h] at hl
  simp only [normLit]
  revert hl; cases q.2 <;> cases (litOf (Rel.norm q.1)).1.B ρ <;> cases (litOf (Rel.norm q.1)).2 <;> simp

theorem normLit_B' (ρ : Env) (q : Tm × Bool) (h : (normLit q).1.B ρ = (normLit q).2) : q.1.B ρ = q.2 := by
  have hl := litOf_B ρ (Rel.norm q.1)
  rw [norm_B] at hl
  simp only [normLit] at h
  revert hl h; cases q.2 <;> cases q.1.B ρ <;> cases (litOf (Rel.norm q.1)).1.B ρ <;>
    cases (litOf (Rel.norm q.1)).2 <;> simp

theorem TabN.norm_ok {tab : TabN} (ht : TabNOk tab) : TabOk tab.norm := by
  intro e he ρ hP
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  simp only [norm_B]
  exact ht e0 he0 ρ (fun q hq => normLit_B' ρ q (hP _ (List.mem_map.2 ⟨q, hq, rfl⟩)))

/-- `decTabSub` over the normalised table. -/
def decTabN (tab : TabN) (dec : Path → Tm → Option Bool) : Path → Tm → Option Bool :=
  decTabSub tab.norm dec

theorem decTabN_sound {tab : TabN} {dec : Path → Tm → Option Bool} (ht : TabNOk tab)
    (hd : DecSound dec) : DecSound (decTabN tab dec) :=
  decTabSub_sound (TabN.norm_ok ht) hd

private def TabN.asLiterals (tab : TabN) : TabN :=
  tab.map fun e => (e.1.map normLit, normLit e.2)

private theorem TabN.asLiterals_ok {tab : TabN} (ht : TabNOk tab) : TabOk tab.asLiterals := by
  intro e he ρ hP
  obtain ⟨original, member, rfl⟩ := List.mem_map.1 he
  exact normLit_B ρ original.2 (ht original member ρ
    (fun q hq => normLit_B' ρ q (hP _ (List.mem_map.2 ⟨q, hq, rfl⟩))))

/-- Add the proved conclusions in the same literal form as the path premises. -/
def decAugN (tab : TabN) (d : Path → Tm → Option Bool) : Path → Tm → Option Bool :=
  decAug tab.asLiterals d

theorem decAugN_sound {tab : TabN} {d : Path → Tm → Option Bool} (ht : TabNOk tab)
    (hd : DecSound d) : DecSound (decAugN tab d) :=
  decAug_sound (TabN.asLiterals_ok ht) hd

/-- Apply the dependency layers in the order supplied by the replay. -/
def decAugLayers (layers : List TabN) (dec : Path → Tm → Option Bool) : Path → Tm → Option Bool :=
  match layers with
  | [] => dec
  | _ :: _ =>
    let augmented := layers.foldr decAugN dec
    fun P t => match Path.lookup P t with
      | some b => some b
      | none => augmented P t

theorem decAugLayers_sound {layers : List TabN} {dec : Path → Tm → Option Bool}
    (facts : ∀ layer ∈ layers, TabNOk layer) (sound : DecSound dec) :
    DecSound (decAugLayers layers dec) := by
  have foldSound : DecSound (layers.foldr decAugN dec) := by
    induction layers with
    | nil => exact sound
    | cons layer rest ih =>
      exact decAugN_sound (facts layer List.mem_cons_self)
        (ih (fun t ht => facts t (List.mem_cons_of_mem _ ht)))
  cases layers with
  | nil => exact sound
  | cons layer rest =>
    intro ρ P t b h hP
    simp only [decAugLayers] at h
    split at h
    · rename_i value found
      cases h
      exact lookup_sound ρ P t b found hP
    · exact foldSound ρ P t b h hP

private def lookupKey : Nat → Tm → UInt64
  | 0, _ => 0
  | n + 1, t =>
    match t with
    | .var i => mixHash 1 i.toUInt64
    | .hv s i => mixHash (if s then 2 else 3) i.toUInt64
    | .lit w => mixHash 4 w.toNat.toUInt64
    | .br _ a b => mixHash 5 (mixHash (lookupKey n a) (lookupKey n b))
    | .rop _ a b => mixHash 6 (mixHash (lookupKey n a) (lookupKey n b))
    | .rwop _ a b => mixHash 7 (mixHash (lookupKey n a) (lookupKey n b))
    | .ld _ m a => mixHash 8 (mixHash (lookupKey n m) (lookupKey n a))
    | .mvar i => mixHash 9 i.toUInt64
    | .bnot c => mixHash 10 (lookupKey n c)
    | _ => 11

private def bucketOf (t : Tm) : Nat := (lookupKey 5 t).toNat % 128

/-- Consult only rows for the queried literal. Their premises are decided by earlier layers. -/
private def lookupWith (tab : TabN) (earlier : Path → Tm → Option Bool) :
    Path → Tm → Option Bool :=
  let rows := tab.toArray
  let buckets := tab.zipIdx.foldr (fun (e, i) acc =>
    acc.modify (bucketOf e.2.1) (i :: ·)) (Array.replicate 128 ([] : List Nat))
  fun P t =>
    let q := litOf t
    (buckets[bucketOf q.1]?.getD []).findSome? fun i => do
      let e ← rows[i]?
      if e.2.1 == q.1 && e.1.all (fun r => earlier P r.1 == some r.2) then
        some (e.2.2 == q.2)
      else none

private theorem lookupWith_sound {tab : TabN} {earlier : Path → Tm → Option Bool}
    (ht : TabOk tab) (he : DecSound earlier) : DecSound (lookupWith tab earlier) := by
  intro ρ P t b h hP
  unfold lookupWith at h
  obtain ⟨i, _, hit⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨entry, get, result⟩ := Option.bind_eq_some_iff.mp hit
  have member : entry ∈ tab := List.mem_of_getElem? (by simpa using get)
  split at result
  · rename_i accepts
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at accepts
    have holds := ht entry member ρ (fun r hr => he ρ P r.1 r.2 (accepts.2 r hr) hP)
    rw [litOf_B, ← accepts.1, holds]
    exact Option.some.inj result
  · cases result

/-- Table-only replay. Earlier layers serve as dependencies for later rows and the final table. -/
def decLookupLayers (layers : List TabN) (tab : TabN) : Path → Tm → Option Bool :=
  let earlier := layers.foldl (fun d layer => decOr d (lookupWith layer.asLiterals d)) Path.lookup
  decOr earlier (lookupWith tab.asLiterals earlier)

theorem decLookupLayers_sound {layers : List TabN} {tab : TabN}
    (facts : ∀ layer ∈ layers, TabNOk layer) (ht : TabNOk tab) :
    DecSound (decLookupLayers layers tab) := by
  have layersSound (base : Path → Tm → Option Bool) (hb : DecSound base) :
      DecSound (layers.foldl (fun d layer => decOr d (lookupWith layer.asLiterals d)) base) := by
    induction layers generalizing base with
    | nil => exact hb
    | cons layer rest ih =>
      exact ih (fun t h => facts t (List.mem_cons_of_mem _ h)) _
        (decOr_sound hb (lookupWith_sound (TabN.asLiterals_ok (facts layer List.mem_cons_self)) hb))
  have earlier := layersSound Path.lookup lookup_sound
  exact decOr_sound earlier (lookupWith_sound (TabN.asLiterals_ok ht) earlier)

end NoCompiler.Rel
