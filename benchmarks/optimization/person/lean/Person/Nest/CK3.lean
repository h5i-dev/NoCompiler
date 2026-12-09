import Person.Nest.TabL
import Person.Nest.DecS
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem hckL_3 : SL.check Lowered.isa (Person.NestDec.decS decFast decV) Person.ConvCodes.cLc Person.ConvHotGen.Elf.Drc = true := by native_decide
end Person.ConvNest
