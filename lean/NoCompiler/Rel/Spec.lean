import NoCompiler.Rel.Spec.Refine
import NoCompiler.Core.Equiv

/-!
`NoCompiler.Rel.Spec`: what a relational result says, for any machine: `Core.Equiv` (`Run`,
`PartialEquiv`) and `Core.Refine` (the one-way relations), grouped by `Rel.Spec.Refine`. An ISA
states its results through an adapter: RV64's `ISA.RV64.Rel.Equiv` (`Run`, `Obs.Eq`,
`PartialEquiv` over the RV64 machine).
-/
