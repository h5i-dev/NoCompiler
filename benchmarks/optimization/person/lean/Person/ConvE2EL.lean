import Person.ConvE2E
import Person.Nest.HreadL

/-! `conv_e2e` with L's finish (`finL`, `D8L`): its hypotheses `hD8` and `hread` discharged
(`Person.Nest.HreadL`, by hand). -/
namespace Person.ConvE2E

/-- `conv_e2e` without `hD8`, `hread` and `hdec` (the decider fixed: `ConvDec.dec`). -/
def conv_e2e_L := @conv_e2e (fin := Person.ConvNest.finL) (D8 := Person.ConvNest.D8L)
  (hD8 := Person.ConvNest.hD8L NoCompiler.Rel.Lowered.mach.uf) (hread := Person.ConvNest.hreadL_closed NoCompiler.Rel.Lowered.mach.uf)
  (dec := NoCompiler.Rel.Reorder.ConvDec.dec) (hdec := NoCompiler.Rel.Reorder.ConvDec.dec_sound)

end Person.ConvE2E
