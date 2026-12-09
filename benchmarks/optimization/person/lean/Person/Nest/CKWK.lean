import Person.Nest.CKWE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckw_K : headsL.all (fun o => dL o.2.1 (eqT (SL.eT o.1 SL.rank) (.rop .add (SL.sT dL SL.rank) (.lit 1))) == some true && dL o.2.1 (.br .bltu (SL.eT o.1 SL.rank) (SL.sT dL SL.N)) == some true && dL o.2.1 (eqT (SL.eT o.1 SL.N) (SL.sT dL SL.N)) == some true && SL.bufs.all (fun B => B.endOk dL SL.C 3 o)) = true := by native_decide
end Person.ConvNest
