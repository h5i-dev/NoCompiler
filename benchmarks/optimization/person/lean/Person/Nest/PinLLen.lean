import Person.Nest.PinLDef

namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem pinL_Len : endsL.all (fun e => e.2.2.length == 1) = true := by native_decide

end Person.ConvNest
