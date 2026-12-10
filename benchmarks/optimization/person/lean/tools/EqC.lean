import Person.Fast.CheckL
import Person.Nest.HvalLFacts
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
set_option maxRecDepth 100000
example : Person.Fast.L.certSpec.C = Person.ConvNest.SL.C := by decide +kernel
example : Person.Fast.L.certSpec.start = Person.ConvNest.SL.start := by decide +kernel
example : Person.Fast.L.certSpec.cells = Person.ConvNest.SL.cells := by decide +kernel
