import Person.Nest.PinLDef

namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem pinL_Mem : endsL.all (fun e => e.2.2.all fun r => match r.1 with | .sum J => J.memOk r.2.2 2384 1 | .map _ => false) = true := by native_decide

end Person.ConvNest
