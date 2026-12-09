import Person.Nest.CKRE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckr_F : headsR.all (fun o => SR.C.facts.all (fun f => dR o.2.1 (norm (simpP dR o.2.1 (substUsing (thR o) (muR o) f))) == some true)) = true := by native_decide
end Person.ConvNest
