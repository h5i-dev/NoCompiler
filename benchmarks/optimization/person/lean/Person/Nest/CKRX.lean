import Person.Nest.CKRE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckr_X : exitsR.all (fun o => SR.endOk Lowered.isa dR o) = true := by native_decide
end Person.ConvNest
