import Person.Nest.TabR
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
theorem hvR_tab : SR.visitOk Lowered.isa (decTab tabR Person.LevelDec.decV) oT lT limT = true := by
  native_decide

end Person.ConvNest
