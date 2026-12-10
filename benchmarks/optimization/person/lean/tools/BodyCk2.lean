import Person.ConvBodyMeets
import Person.ConvBodyLemmas
open NoCompiler NoCompiler.Typed
set_option maxRecDepth 200000
def fB : Fn := Export.conv_body_rq_typed.fn_nc_conv_body.assuming Person.ConvBodyLemmas.lemmas
#eval [42, 52, 67].map fun k => (k, fB.instr Person.ConvFinal.cRcF k)
