import Person.Nest.TabL
import Person.Nest.DecS
import NoCompiler.Rel.Symbolic.WExact
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
/-- L's loop: its indices are `int` (`addw`/`mulw`), made exact by the path's bounds (`decWx`). -/
theorem hckL_w : SL.check Lowered.isa (Person.NestDec.decS (decWx decFast) (decWx decV))
    Person.ConvCodes.cLc Person.ConvHotGen.Elf.Drc = true := by native_decide
end Person.ConvNest
