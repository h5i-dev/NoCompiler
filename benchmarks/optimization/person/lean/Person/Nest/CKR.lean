import Person.Nest.TabR
import Person.Nest.DecS
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem hckR_0 : SR.check Lowered.isa (Person.NestDec.decS decFast decV) Person.ConvCodes.cRc Person.ConvHotGen.Elf.Drc = true := by native_decide
end Person.ConvNest
