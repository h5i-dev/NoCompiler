import Person.Conv.FastPath.Prelude.Left
import Person.Conv.FastPath.Epilogue
import Person.Conv.FastPath.Reorder.LevelDecision
open NoCompiler.ISA.RV64

/-! # L's entry segment: the prelude spec from the entry to the oc head, checked one-sided. -/
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

/-- L's prelude as a one-sided spec: pre-l.cert's start, the block's head (rank 0) as its exit. -/
def preLB : Spec := { BCI.R.left.asPre XL.left with hints := RC.hints ++ XL.hints }


end Person.ConvReorder
