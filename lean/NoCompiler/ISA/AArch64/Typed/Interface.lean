import NoCompiler.ISA.AArch64.Typed.Sem
import NoCompiler.Typed.Interface

/-! AArch64's `NoCompiler.ISA.AArch64.Typed.Sig.Pre`/`Post` are `NoCompiler.Typed.MachineView.Pre`/`Post` at `machine` (by `rfl`). -/
namespace NoCompiler.ISA.AArch64.Typed

open NoCompiler.Typed NoCompiler.Logic

/-- AArch64 as a `NoCompiler.Typed.MachineView`: 64-bit words, 8-byte fields, x0..x30 and sp as 0..31. -/
def machine : MachineView where
  w := 64
  k := 8
  State := Arm64.State
  reg s r := NoCompiler.ISA.AArch64.reg s r
  mem s := NoCompiler.ISA.AArch64.mem s
  sp s := NoCompiler.ISA.AArch64.reg s NoCompiler.ISA.AArch64.Reg.sp

theorem pre_eq (σ : Sig) (T : TokEnv) (ι : Val) (F : TokFp) (s : Arm64.State) :
    NoCompiler.ISA.AArch64.Typed.Sig.Pre σ T ι F s = machine.Pre σ T ι F s := rfl

theorem post_eq (σ : Sig) (T : TokEnv) (ι : Val) (F : TokFp) (s s' : Arm64.State) :
    NoCompiler.ISA.AArch64.Typed.Sig.Post σ T ι F s s' = machine.Post σ T ι F s s' := rfl

end NoCompiler.ISA.AArch64.Typed
