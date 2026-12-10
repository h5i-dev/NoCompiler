import Person.ConvPatchRun
open NoCompiler NoCompiler.Rel Person.ConvGuard
def spE : Tm := .rop .add (.var 2) (.lit (0#64 - 96#64))
def at' (k : Nat) : Tm := .rop .add spE (.lit (BitVec.ofNat 64 k))
#eval (patchOuts.getD []).length
#eval (patchOuts.getD []).map fun o => (endOk o, base o.1.mem == .mvar 0,
  (stores o.1.mem).all (fun p => inZone 96 p.1 p.2),
  [0, 8, 16, 24].map fun k => Tm.short (resolveP decTr o.2 .ld o.1.mem (at' k)))
