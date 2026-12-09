import Person.Nest.PinLDef

namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem pinL_T3 : endsL.all (fun e => e.2.2.all fun r => match r.1 with | .sum J => J.pinOk dL r.2.2 e.2.1 [tgL[3]!] | .map _ => false) = true := by native_decide

end Person.ConvNest
