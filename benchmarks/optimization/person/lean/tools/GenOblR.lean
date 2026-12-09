import Person.Nest.CKRE
import NoCompiler.Rel.Symbolic.Obl

/-! Generator (a tool, not a proof): R's loop check with a decider that, where `baseR` leaves a
query open, prints it (`OBL`) and assumes it true. -/
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvNest

def baseR : Path → Tm → Option Bool :=
  decOr (decAug tabR (decWx decFast)) (decAug tabR (decWx Person.LevelDec.decV))

def logO (P : Path) (c : Tm) : Option Bool :=
  dbgTrace ("OBL " ++ (repr (shrinkP P c 8 (leaves c), c)).pretty 100000000) fun _ => some true

def dO : Path → Tm → Option Bool := fun P c =>
  let c' := norm (simpP baseR P c)
  match baseR P c' with
  | some b => some b
  | none => match baseR P c with
    | some b => some b
    | none => logO P c'

def endsO := (SR.runs Lowered.isa dO Person.ConvCodes.cRc Person.ConvHotGen.Elf.Drc).getD []

#eval do
  let es := endsO
  IO.eprintln s!"ENDS {es.length} static {SR.static} pre {SR.pre Lowered.isa}"
  IO.eprintln s!"CHECK {es.all (SR.endOk Lowered.isa dO)}"
