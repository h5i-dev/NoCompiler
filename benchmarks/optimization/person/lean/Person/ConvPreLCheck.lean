import Person.ConvPreLObA
import Person.ConvPreLEndOk
import Person.ConvPreLPre

/-! L's prelude check (entry 0x8d3e8 → oc head 0x8d69c), from its parts. -/
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem preL_check : preLB.check Lowered.isa decP Person.ConvCodes.cLc Person.ConvHotGen.Elf.Drc = true :=
  Spec.check_of_ends (n := 1) (hpre := preL_pre) (hn := preL_n) (he := fun i hi => by
    have : i = 0 := by omega
    subst this; exact preL_end0)

end Person.ConvReorder
