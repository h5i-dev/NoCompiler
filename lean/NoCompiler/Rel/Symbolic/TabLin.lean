import NoCompiler.Rel.Symbolic.TabN
import NoCompiler.Rel.Symbolic.Arith
import NoCompiler.Rel.Symbolic.LemmaSound

/-! The linear entries of a decision table, each refuted once (`ref`, e.g. `refutes`) with its
claim negated: the table is then `TabNOk`. Each query is the entry's few literals, not a path. -/
namespace NoCompiler.Rel

/-- The entry's premises and its claim negated, normalised. -/
def TabN.query (e : Path × Tm × Bool) : List (Tm × Bool) :=
  e.1.map normLit ++ [normLit (e.2.1, !e.2.2)]

def linOk (ref : List (Tm × Bool) → Bool) (tab : TabN) : Bool :=
  tab.all fun e => ref (TabN.query e)

theorem linOk_sound {ref : List (Tm × Bool) → Bool} (href : RefSound ref) {tab : TabN}
    (h : linOk ref tab = true) : TabNOk tab := by
  intro e he ρ hP
  have hq := List.all_eq_true.1 h e he
  cases hb : e.2.1.B ρ == e.2.2 with
  | true => exact beq_iff_eq.1 hb
  | false =>
    exfalso
    apply href _ hq ρ
    intro q hq'
    simp only [TabN.query, List.mem_append, List.mem_map, List.mem_singleton] at hq'
    rcases hq' with ⟨q0, hq0, rfl⟩ | rfl
    · exact normLit_B ρ q0 (hP q0 hq0)
    · apply normLit_B ρ
      revert hb; cases e.2.1.B ρ <;> cases e.2.2 <;> simp

/-- Two tables proved apart (linear entries by `linOk`, the rest by hand) together. -/
theorem TabNOk.append {t1 t2 : TabN} (h1 : TabNOk t1) (h2 : TabNOk t2) : TabNOk (t1 ++ t2) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact h1 e he
  · exact h2 e he

end NoCompiler.Rel

namespace NoCompiler.Rel

/-- Entries each decided by a sound decider on its own premises. -/
def decOk (d : Path → Tm → Option Bool) (tab : TabN) : Bool :=
  tab.all fun e => d (e.1.map normLit) (norm e.2.1) == some e.2.2

theorem decOk_sound {d : Path → Tm → Option Bool} (hd : DecSound d) {tab : TabN}
    (h : decOk d tab = true) : TabNOk tab := by
  intro e he ρ hP
  have hq := beq_iff_eq.1 (List.all_eq_true.1 h e he)
  have := hd ρ _ _ _ hq (fun q hq' => by
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq'
    exact normLit_B ρ q0 (hP q0 hq0))
  rwa [norm_B] at this

/-- Check each arithmetic fact with its supplied lemma instance and path lookup. -/
def hintChecksOk (entries : List (Hint × (Path × Tm × Bool))) : Bool :=
  entries.all fun e => decOk (decLem [e.1] Path.lookup) [e.2]

theorem hintChecks_sound {entries : List (Hint × (Path × Tm × Bool))}
    (ok : hintChecksOk entries = true) : TabNOk (entries.map Prod.snd) := by
  intro e member ρ path
  obtain ⟨checked, hm, rfl⟩ := List.mem_map.mp member
  have valid := List.all_eq_true.mp ok checked hm
  exact decOk_sound (decLem_sound lookup_sound) valid _ (by simp) ρ path

end NoCompiler.Rel
