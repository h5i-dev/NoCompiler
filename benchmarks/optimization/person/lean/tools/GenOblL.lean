import Person.Nest.PinLDef
import Person.Nest.ValLDef
import Person.Nest.BaseL

/-! Generator (a tool, not a proof): L's loop check, value check and jump check with a decider
that, where `baseL` leaves a query open, prints it (`OBL`, its path shrunk to the literals it
shares variables with) and assumes it true. The printed obligations become `Person.Nest.OblL`. -/
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvNest

/-- Log `(P', c')` (the query simplified as `decS` does) and assume it. -/
def logO (P : Path) (c : Tm) : Option Bool :=
  dbgTrace ("OBL " ++ (repr (shrinkP P c 8 (leaves c), c)).pretty 100000000) fun _ => some true

/-- `decS baseL baseL`, then: log the simplified query and assume it. The final decider
`decS f f` with `f := decAfter oblL baseL` simplifies the same way (the table holds no inner
queries) and finds the logged term in the table. -/
def dO : Path → Tm → Option Bool := fun P c =>
  let c' := norm (simpP baseL P c)
  match baseL P c' with
  | some b => some b
  | none => match baseL P c with
    | some b => some b
    | none => logO P c'

def endsO := (SL.runs Lowered.isa dO Person.ConvCodes.cLc Person.ConvHotGen.Elf.Drc).getD []

#eval do
  let es := endsO
  IO.eprintln s!"ENDS {es.length} static {SL.static} pre {SL.pre Lowered.isa}"
  let ck := es.all (SL.endOk Lowered.isa dO)
  IO.eprintln s!"CHECK {ck}"
  let vo := es.all fun o => (SL.cells.zip [vL]).all fun p =>
    eqUnder dO 4 o.2.1 (byteAt o.1.mem (SL.sT dO p.1) 0) p.2
  IO.eprintln s!"VAL {vo}"
  let po := es.all fun e => e.2.2.length == 1 && e.2.2.all fun r => match r.1 with
    | .sum J => J.pinOk dO r.2.2 e.2.1 tgL && J.memOk r.2.2 2384 1 && r.2.1 == 0 &&
        J.g == gL && J.N == Tm.var 36 && J.k == 32 && J.a == 33 && J.w32
    | .map _ => false
  IO.eprintln s!"PIN {po}"
