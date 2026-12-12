import NoCompiler.Rel.Symbolic.Obl
import NoCompiler.Rel.Symbolic.Arithmetic.NormSound
import NoCompiler.ISA.RV64.Rel.SoundStep

/-! Tactics and lemmas for proving obligations (`∀ ρ, P.Holds ρ → t.B ρ = true`) by hand:
`obl_intro` turns the path into one hypothesis per literal. -/
namespace NoCompiler.Rel

theorem holds_cons {ρ : Env} {q : Tm × Bool} {P : Path} :
    Path.Holds ρ (q :: P) ↔ q.1.B ρ = q.2 ∧ Path.Holds ρ P := by
  simp [Path.Holds]

theorem holds_nil {ρ : Env} : Path.Holds ρ [] ↔ True := by simp [Path.Holds]

/-- Intro `ρ` and split the path into its literals. -/
macro "obl_intro" : tactic =>
  `(tactic| (intro ρ hP; simp only [holds_cons, holds_nil, and_true] at hP))

end NoCompiler.Rel
