import Person.ConvPreL
import Person.ConvEpi

/-! # L's entry segment: the prelude spec from the entry to the oc head, checked one-sided. -/
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

/-- L's prelude as a one-sided spec: pre-l.cert's start, the block's head (rank 0) as its exit. -/
def preLB : Spec := BCI.R.left.asPre XL.left

/-- L's prelude check (decFast). Not yet true: the oc head cut's obligations (see coord.md 17:45). -/
def preLCheck : Bool := preLB.check Lowered.isa decFast Person.ConvCodes.cLc Person.ConvHotGen.Elf.Drc

end Person.ConvReorder
