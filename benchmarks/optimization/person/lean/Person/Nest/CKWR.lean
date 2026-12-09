import Person.Nest.CKWE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckw_R : headsL.all (fun o => Lowered.isa.cutOk o.1 o.1 && SL.C.vars.all (fun v => match thL o v with | some t => isWT t | none => false) && (SL.C.base o.1 o.1).isM && SL.C.regsL.all (fun q => eqUnder dL 4 o.2.1 (substUsing (thL o) (muL o) q.2) (get o.1 q.1))) = true := by native_decide
end Person.ConvNest
