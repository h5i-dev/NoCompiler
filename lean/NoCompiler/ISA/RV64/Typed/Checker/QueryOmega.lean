import NoCompiler.ISA.RV64.Typed.Checker.Assuming

open NoCompiler.Logic

/-! `query_omega raw q`: proves `q.Valid` for a residual query `q` whose hypotheses are
    `raw.flatMap Constr.conjuncts`, by unfolding the listed constraints and `omega` (the generated
    residual-obligation files, one call per query). -/

namespace NoCompiler.ISA.RV64.Typed
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

macro "query_omega " raw:ident q:ident : tactic => `(tactic| (
  intro ι h
  replace h : ∀ p ∈ $raw, p.holds ι := fun p hp =>
    Constr.conjuncts_holds fun c hc => h c (List.mem_flatMap.mpr ⟨p, hp, hc⟩)
  simp only [$raw:ident, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp only [$q:ident]
  simp [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_mk, IExpr.add, IExpr.lit, IExpr.eval] at *
  all_goals omega))

private def exampleRaw : List Constr :=
  [.le { const := 0 } { const := -8, terms := [(1, 0)] }, .le { const := 0 } { const := 256, terms := [(-1, 0)] }]
private def exampleQuery : Query :=
  ⟨exampleRaw.flatMap Constr.conjuncts, .le { const := 0 } { const := 0, terms := [(1, 0)] }⟩
example : exampleQuery.Valid := by query_omega exampleRaw exampleQuery

end NoCompiler.ISA.RV64.Typed
