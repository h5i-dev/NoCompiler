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

private def countMore (k n : Tm) : Tm :=
  .br .bne (.rop .sub (.rop .sub n k) (.lit 1)) (.lit 0)

/-- The two branches of a loop whose machine counter holds the remaining count. -/
def countdownFacts (k n : Tm) : TabN :=
  let next := NLemma.addT k (.lit 1)
  let bound := (NLemma.ltT k n, true)
  [([bound, (countMore k n, true)], NLemma.ltT next n, true),
   ([bound, (countMore k n, false)], NLemma.eqT next n, true)]

theorem countdownFacts_sound (k n : Tm) : TabNOk (countdownFacts k n) := by
  have numbers (ρ : Env) (lt : (k.W ρ).toNat < (n.W ρ).toNat) :
      ((NLemma.addT k (.lit 1)).W ρ).toNat = (k.W ρ).toNat + 1 ∧
      ((n.W ρ - k.W ρ - 1 : Word).toNat = (n.W ρ).toNat - (k.W ρ).toNat - 1) := by
    have hn := (n.W ρ).isLt
    constructor
    · rw [NLemma.addT_W]
      change ((k.W ρ).toNat + 1) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    · have hk : k.W ρ ≤ n.W ρ := by rw [BitVec.le_def]; omega
      have one : (1 : Word) ≤ n.W ρ - k.W ρ := by
        rw [BitVec.le_def, BitVec.toNat_sub_of_le hk]
        change 1 ≤ _
        omega
      rw [BitVec.toNat_sub_of_le one, BitVec.toNat_sub_of_le hk]
      rfl
  have guard (ρ : Env) : (countMore k n).B ρ =
      ((n.W ρ - k.W ρ - 1 : Word) != 0) := rfl
  intro e member ρ holds
  simp only [countdownFacts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have lt := holds (NLemma.ltT k n, true) (List.mem_cons_self)
    have more := holds (countMore k n, true) (List.mem_cons_of_mem _ List.mem_cons_self)
    change (NLemma.ltT k n).B ρ = true at lt
    change (countMore k n).B ρ = true at more
    change (NLemma.ltT (NLemma.addT k (.lit 1)) n).B ρ = true
    rw [NLemma.ltT_B, decide_eq_true_eq] at lt
    obtain ⟨step, left⟩ := numbers ρ lt
    rw [guard, bne_iff_ne] at more
    have positive : ((n.W ρ - k.W ρ - 1 : Word).toNat) ≠ 0 :=
      fun h => more (BitVec.eq_of_toNat_eq h)
    rw [left] at positive
    rw [NLemma.ltT_B, decide_eq_true_eq, step]
    omega
  · have lt := holds (NLemma.ltT k n, true) (List.mem_cons_self)
    have last := holds (countMore k n, false) (List.mem_cons_of_mem _ List.mem_cons_self)
    change (NLemma.ltT k n).B ρ = true at lt
    change (countMore k n).B ρ = false at last
    change (NLemma.eqT (NLemma.addT k (.lit 1)) n).B ρ = true
    rw [NLemma.ltT_B, decide_eq_true_eq] at lt
    obtain ⟨step, left⟩ := numbers ρ lt
    rw [guard, bne_eq_false_iff_eq] at last
    have zero := congrArg BitVec.toNat last
    rw [left] at zero
    rw [NLemma.eqT_B, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [step]
    change _ = 0 at zero
    omega

end NoCompiler.Rel
