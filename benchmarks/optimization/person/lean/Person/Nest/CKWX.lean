import Person.Nest.CKWE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckw_X : exitsL.all (fun o => SL.endOk Lowered.isa dL o) = true := by native_decide
end Person.ConvNest
