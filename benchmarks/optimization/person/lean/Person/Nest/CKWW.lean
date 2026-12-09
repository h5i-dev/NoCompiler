import Person.Nest.CKWE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckw_W : endsL.all (fun o => SL.writesOk Lowered.isa dL o && SL.bufsOk) = true := by native_decide
end Person.ConvNest
