import Person.ConvPatchRun
import Person.ConvGuardImg
open NoCompiler NoCompiler.Rel Person.ConvGuard
def spE : Tm := .rop .add (.var 2) (.lit (0#64 - 96#64))
def rd (o : NoCompiler.Rel.Side × Path) (k : Nat) : Tm :=
  resolveP decTr o.2 .ld o.1.mem (.rop .add spE (.lit (BitVec.ofNat 64 k)))
#eval (match patchOuts with
  | none => "none"
  | some os => String.intercalate "\n=====\n" (os.map fun o =>
    s!"endOk {endOk o} base {base o.1.mem == Tm.mvar 0}\n" ++
    String.intercalate "\n" ((stores o.1.mem).map fun (p : Tm × Nat) => s!"  st {inZone 112 p.1 p.2} {reprStr p.1}") ++ "\n" ++
    String.intercalate "\n" ([0, 8, 16, 24].map fun k => s!"  rd {k}: {reprStr (rd o k)}")))
