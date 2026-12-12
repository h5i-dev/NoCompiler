import NoCompiler.ISA.Armv7EM.Typed.Guarantees
import NoCompiler.ISA.Armv7EM.Typed.Exit
import NoCompiler.ISA.Armv7EM.Typed.Interface
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness

/-!
The ARMv7E-M typed checker API: `Fn`, `Fn.check`, `Prog.check`, and their soundness theorems,
all in `NoCompiler.ISA.Armv7EM.Typed`. `check_soundIn`/`check_soundF` conclude `MeetsTotal`
(= `MeetsF`).
-/
