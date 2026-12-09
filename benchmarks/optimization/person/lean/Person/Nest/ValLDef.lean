import Person.Nest.CKWE
import Person.Nest.FinT

namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

/-- `valOk`'s per-end test on L's ends. -/
def valEndL (o : Rel.Side × Path × List JRec) : Bool :=
  (SL.cells.zip [vL]).all fun p => eqUnder dL 4 o.2.1 (byteAt o.1.mem (SL.sT dL p.1) 0) p.2

end Person.ConvNest
