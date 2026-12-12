import NoCompiler.Rel.Symbolic.Term

/-! # The conditions of a nonzero conjunction of 0/1 words

A word computed as `c₁ & c₂ & …` of comparison results (`slt`, `sltu`, `b2w`) is nonzero only
when every comparison holds: `andLeaves t` lists those comparisons as conditions, and
`andLeaves_sound` gives each of them from `t ≠ 0`. Other leaves contribute nothing. -/

namespace NoCompiler.Rel
open NoCompiler

/-- The comparisons a nonzero `and` chain implies. -/
def andLeaves : Tm → List Tm
  | .rop .and a b => andLeaves a ++ andLeaves b
  | .rop .sltu a b => [.br .bltu a b]
  | .rop .slt a b => [.br .blt a b]
  | .b2w c => [c]
  | _ => []

theorem bool64_ne_zero {b : Bool} (h : bool64 b ≠ 0) : b = true := by
  cases b <;> simp_all [bool64]

theorem andLeaves_sound (ρ : Env) (t : Tm) : t.W ρ ≠ 0 → ∀ c ∈ andLeaves t, c.B ρ = true := by
  fun_induction andLeaves t with
  | case1 a b iha ihb =>
    intro h c hc
    have hab : a.W ρ &&& b.W ρ ≠ 0 := h
    have ha : a.W ρ ≠ 0 := fun e => hab (by rw [e]; simp)
    have hb : b.W ρ ≠ 0 := fun e => hab (by rw [e]; simp)
    rcases List.mem_append.mp hc with hc | hc
    · exact iha ha c hc
    · exact ihb hb c hc
  | case2 a b =>
    intro h c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact bool64_ne_zero h
  | case3 a b =>
    intro h c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact bool64_ne_zero h
  | case4 c' =>
    intro h c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact bool64_ne_zero h
  | case5 => intro _ c hc; simp at hc

end NoCompiler.Rel
