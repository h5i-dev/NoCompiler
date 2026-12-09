import Person.Nest.CKRE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckr_M : headsR.all (fun o => memEq Lowered.isa (eqUnder dR 4 o.2.1) none (substUsing (thR o) (muR o) SR.C.memL) o.1.mem) = true := by native_decide
end Person.ConvNest
