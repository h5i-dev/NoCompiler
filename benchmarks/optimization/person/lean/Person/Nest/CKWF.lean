import Person.Nest.CKWE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckw_F : headsL.all (fun o => SL.C.facts.all (fun f => dL o.2.1 (norm (simpP dL o.2.1 (substUsing (thL o) (muL o) f))) == some true)) = true := by native_decide
end Person.ConvNest
