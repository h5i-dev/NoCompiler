import NoCompiler.ISA.RV64.Typed.Checker

/-! # Which points of a function the RV64 typed checker rejects

`Fn.failedPoints f c`: the points `k` (instruction indices from the entry) whose check
`f.instr c k` fails, for a report when `f.check c` is false. Not part of any proof. -/

namespace NoCompiler.ISA.RV64.Typed.Fn
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed.Fn

def failedPoints (f : Fn) (c : Code) : List Nat :=
  (List.range f.size).filter fun k => !f.instr c k

end NoCompiler.ISA.RV64.Typed.Fn
