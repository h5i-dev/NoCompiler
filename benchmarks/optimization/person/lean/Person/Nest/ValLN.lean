import Person.Nest.ValLDef

namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem valL_n : decide (endsL.length ≤ 48) = true := by native_decide

end Person.ConvNest
