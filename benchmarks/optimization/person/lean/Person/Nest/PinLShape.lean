import Person.Nest.PinLDef

namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem pinL_Shape : endsL.all (fun e => e.2.2.all fun r => match r.1 with | .sum J => r.2.1 == 0 && J.g == gL && J.N == .var 36 && J.k == 32 && J.a == 33 && J.w32 | .map _ => false) = true := by native_decide

end Person.ConvNest
