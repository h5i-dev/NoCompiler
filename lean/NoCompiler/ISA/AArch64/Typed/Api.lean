import NoCompiler.ISA.AArch64.Typed.Guarantees
import NoCompiler.ISA.AArch64.Typed.Exit
import NoCompiler.ISA.AArch64.Typed.Interface
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness

/-!
The AArch64 typed checker API: `Fn`, `Fn.check`, and its soundness theorems, all in
`NoCompiler.ISA.AArch64.Typed`. `check_soundIn`/`check_soundF` conclude `MeetsTotal`
(= `MeetsF`), `check_soundP`/`check_soundP0` `MeetsPartial` (= `MeetsFP`).
-/
