import Person.Nest.CKWE
import Person.Nest.ValLDef

namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem valL_3 : ((endsL.drop 18).take 6).all valEndL = true := by native_decide

end Person.ConvNest
