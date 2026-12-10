import Person.ConvBodyMeets
open NoCompiler NoCompiler.Typed
def fLog : Fn := let f := Export.conv_body_rq_typed.fn_nc_conv_body
  { f with types := f.types.map fun p => (p.1, { p.2 with certs := .log p.1 }) }
#eval [42, 52, 67].map fun k => (k, fLog.instr Person.ConvFinal.cRcF k)
