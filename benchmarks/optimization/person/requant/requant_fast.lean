/-
Lean proofs of the goals in `requant_fast.lem` (person's requant against the fast candidate),
named there with `(proof lean requant_fast.lean NAME)`. The proofs are in the `Person`
library (benchmarks/optimization/person/lean; not a default target: run `lake build Person.Targets.Function`,
or just `lake build Person.Requant.Goals`, before `--lean-check`) (`Person.Requant.Goals`, tactic
`Person.Requant.Bv`). They use `bv_decide`: besides the standard axioms, its native axioms
(`…._native.bv_decide.ax_…`), so they do not serve `--kernel`.
-/
import Person.Requant.Goals
open NoCompiler.ISA.RV64.Rel

open NoCompiler NoCompiler.Rel

theorem slow_1 : type_of% @Person.Requant.Goals.slow_1 := @Person.Requant.Goals.slow_1
theorem goal_2 : type_of% @Person.Requant.Goals.goal_2 := @Person.Requant.Goals.goal_2
theorem goal_3 : type_of% @Person.Requant.Goals.goal_3 := @Person.Requant.Goals.goal_3
theorem goal_4 : type_of% @Person.Requant.Goals.goal_4 := @Person.Requant.Goals.goal_4
theorem goal_5 : type_of% @Person.Requant.Goals.goal_5 := @Person.Requant.Goals.goal_5
theorem goal_6 : type_of% @Person.Requant.Goals.goal_6 := @Person.Requant.Goals.goal_6
theorem goal_7 : type_of% @Person.Requant.Goals.goal_7 := @Person.Requant.Goals.goal_7
theorem goal_8 : type_of% @Person.Requant.Goals.goal_8 := @Person.Requant.Goals.goal_8
theorem goal_9 : type_of% @Person.Requant.Goals.goal_9 := @Person.Requant.Goals.goal_9
theorem goal_10 : type_of% @Person.Requant.Goals.goal_10 := @Person.Requant.Goals.goal_10
theorem goal_11 : type_of% @Person.Requant.Goals.goal_11 := @Person.Requant.Goals.goal_11
theorem goal_12 : type_of% @Person.Requant.Goals.goal_12 := @Person.Requant.Goals.goal_12
