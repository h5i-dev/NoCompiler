import Person.Nest.CKWE

/-! Generator (a tool): L's explored ends, printed as a Lean term (`ENDS <term>`), to be saved as a
constant and tied to `SL.runs` by one `native_decide`. -/
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvNest

#eval do
  let es := endsL
  IO.eprintln s!"COUNT {es.length}"
  IO.eprintln ("ENDS " ++ (repr es).pretty 1000000000)
