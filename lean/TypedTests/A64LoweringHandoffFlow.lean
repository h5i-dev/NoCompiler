import NoCompiler.ISA.AArch64.Lowering.HandoffFlow

namespace TypedTests.A64LoweringHandoffFlow

open NoCompiler.ISA.AArch64

example : NoCompiler.ISA.AArch64.Lowering.checkHandoff (.system false 0) 0x1000 = true := by decide +kernel
example : NoCompiler.ISA.AArch64.Lowering.checkHandoff (.system false 1) 0x1000 = false := by decide +kernel
example : NoCompiler.ISA.AArch64.Lowering.checkHandoff (.ret (.gpr 30)) 0x1000 = false := by decide +kernel

#print axioms NoCompiler.ISA.AArch64.Lowering.checkHandoff_sound

end TypedTests.A64LoweringHandoffFlow
