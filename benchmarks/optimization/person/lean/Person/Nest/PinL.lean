import Person.Nest.PinLDef

namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem pinsL_ok : pinsL = true := by native_decide

end Person.ConvNest
