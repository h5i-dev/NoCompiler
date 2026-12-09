import Person.Nest.CKWE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckw_M : headsL.all (fun o => memEq Lowered.isa (eqUnder dL 4 o.2.1) none (substUsing (thL o) (muL o) SL.C.memL) o.1.mem) = true := by native_decide
end Person.ConvNest
