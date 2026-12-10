import Person.Fast.DataL
import Person.Fast.FinU
import Person.Nest.FinT
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
#eval (Person.Fast.L.replayValues == [substUsing Person.ConvNest.σL (fun _ => none) Person.Fast.finTU])
#eval Person.Fast.L.replayValues.length
