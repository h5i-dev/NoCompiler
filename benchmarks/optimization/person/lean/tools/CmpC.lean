import Person.ConvBlock
import Person.ConvCert
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
#eval (reprStr Person.ConvReorder.BCI.R.left.C == reprStr Person.ConvCert.replayCert.R.left.C,
  reprStr Person.ConvReorder.BCI.R.left.cells == reprStr Person.ConvCert.replayCert.R.left.cells,
  reprStr Person.ConvReorder.BCI.R.left.rank == reprStr Person.ConvCert.replayCert.R.left.rank,
  reprStr Person.ConvReorder.BCI.R.right.C == reprStr Person.ConvCert.replayCert.R.right.C,
  reprStr Person.ConvReorder.BCI.R.out == reprStr Person.ConvCert.replayCert.R.out)
#eval Person.ConvCert.replayCert.R.left.ccs.length
#eval Person.ConvCert.replayCert.R.left.C.facts.length
