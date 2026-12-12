import NoCompiler.ISA.RV64.Typed.Guarantees
import NoCompiler.ISA.RV64.Typed.Exit
import NoCompiler.ISA.RV64.Typed.Interface
import NoCompiler.ISA.RV64.Typed.Checker.Soundness

/-!
The RV64 typed checker's public names: `Fn`, `Fn.check` and its soundness theorems (all in
`NoCompiler.ISA.RV64.Typed`), plus the shared `Sig` and `TokEnv` re-exported here; they conclude
`MeetsTotal` (= `ISA.RV64.Typed.Meets`) or `MeetsPartial` (= `ISA.RV64.Typed.MeetsP`).
-/
namespace NoCompiler.ISA.RV64.Typed
export NoCompiler.Typed (Sig TokEnv)
end NoCompiler.ISA.RV64.Typed
