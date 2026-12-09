import Person.Nest.CKRE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckr_R : headsR.all (fun o => Lowered.isa.cutOk o.1 o.1 && SR.C.vars.all (fun v => match thR o v with | some t => isWT t | none => false) && (SR.C.base o.1 o.1).isM && SR.C.regsL.all (fun q => eqUnder dR 4 o.2.1 (substUsing (thR o) (muR o) q.2) (get o.1 q.1))) = true := by native_decide
end Person.ConvNest
