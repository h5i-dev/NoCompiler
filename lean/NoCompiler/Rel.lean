import NoCompiler.Rel.Certificate.InferBase
import NoCompiler.Rel.Certificate
import NoCompiler.Rel.Checker.Gen.Check
import NoCompiler.Rel.Checker.Gen.InferPoints
import NoCompiler.Rel.Checker.Gen.Sound
import NoCompiler.Rel.Checker.Gen.Progress
import NoCompiler.Rel.Checker.Smt
import NoCompiler.Rel.Checker.TypeGuided
import NoCompiler.Rel.Checker.TypeView
import NoCompiler.Rel.Checker.TypedPointView
import NoCompiler.Rel.Symbolic.Arithmetic.Decide
import NoCompiler.Rel.Symbolic.DagNMath
import NoCompiler.Rel.Symbolic.Exec
import NoCompiler.Rel.Symbolic.HandGoal
import NoCompiler.Rel.Symbolic.Arithmetic.Norm
import NoCompiler.Rel.Symbolic.Arithmetic.NormSound
import NoCompiler.Rel.Symbolic.Sound
import NoCompiler.Rel.Symbolic.Term
import NoCompiler.Rel.Replacement.Checker.Gen
import NoCompiler.Rel.Replacement.Composition.Congr
import NoCompiler.Rel.Replacement.Composition.L3
import NoCompiler.Rel.Replacement.Composition.Safe
import NoCompiler.Rel.Replacement.Context
import NoCompiler.Rel.Replacement.Context.Seg
import NoCompiler.Rel.Spec
import NoCompiler.Rel.Replacement

/-!
`NoCompiler.Rel`: the relational (equivalence) checker — specification, symbolic terms,
certificates, checker soundness, composition — and region replacement (`NoCompiler/Replacement`).
Entry module: imports every `NoCompiler/Rel/` and `NoCompiler/Replacement/` module.
-/
