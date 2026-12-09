import Person.Nest.CKRE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckr_W : endsR.all (fun o => SR.writesOk Lowered.isa dR o && SR.bufsOk) = true := by native_decide
end Person.ConvNest
