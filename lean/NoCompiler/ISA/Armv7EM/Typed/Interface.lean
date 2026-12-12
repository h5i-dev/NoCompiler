import NoCompiler.ISA.Armv7EM.Typed.Sem
import NoCompiler.Typed.Interface

/-! ARMv7E-M's `NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre`/`Post` are `NoCompiler.Typed.MachineView.Pre`/`Post` at `machine` (by `rfl`). -/
namespace NoCompiler.ISA.Armv7EM.Typed

open NoCompiler.Typed NoCompiler.Logic

/-- ARMv7E-M as a `NoCompiler.Typed.MachineView`: 32-bit words, 4-byte fields, r0..r15 (the signature's
    register numbers mod 16), sp = r13. -/
def machine : MachineView where
  w := 32
  k := 4
  State := NoCompiler.ISA.Armv7EM.State
  reg s r := s.reg (NoCompiler.ISA.Armv7EM.Typed.regOfTyped r)
  mem s := s.mem
  sp s := s.reg NoCompiler.ISA.Armv7EM.Reg4.sp

theorem pre_eq (σ : Sig) (T : NoCompiler.ISA.Armv7EM.Typed.TokEnv32) (ι : Val) (F : NoCompiler.ISA.Armv7EM.Typed.TokFp32)
    (s : NoCompiler.ISA.Armv7EM.State) : NoCompiler.ISA.Armv7EM.Typed.Sig32.Pre σ T ι F s = machine.Pre σ T ι F s := rfl

theorem post_eq (σ : Sig) (T : NoCompiler.ISA.Armv7EM.Typed.TokEnv32) (ι : Val) (F : NoCompiler.ISA.Armv7EM.Typed.TokFp32)
    (s s' : NoCompiler.ISA.Armv7EM.State) : NoCompiler.ISA.Armv7EM.Typed.Sig32.Post σ T ι F s s' = machine.Post σ T ι F s s' := rfl

end NoCompiler.ISA.Armv7EM.Typed
