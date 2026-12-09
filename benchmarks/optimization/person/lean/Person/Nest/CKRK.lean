import Person.Nest.CKRE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckr_K : headsR.all (fun o => dR o.2.1 (eqT (SR.eT o.1 SR.rank) (.rop .add (SR.sT dR SR.rank) (.lit 1))) == some true && dR o.2.1 (.br .bltu (SR.eT o.1 SR.rank) (SR.sT dR SR.N)) == some true && dR o.2.1 (eqT (SR.eT o.1 SR.N) (SR.sT dR SR.N)) == some true && SR.bufs.all (fun B => B.endOk dR SR.C 3 o)) = true := by native_decide
end Person.ConvNest
