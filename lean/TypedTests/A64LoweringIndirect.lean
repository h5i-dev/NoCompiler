import NoCompiler.ISA.AArch64.Lowering.IndirectFlow

namespace TypedTests.A64LoweringIndirect

open NoCompiler.ISA.AArch64

example : NoCompiler.ISA.AArch64.Lowering.checkIndirect (.ret (.gpr 30)) (.gpr 30) 0x1000 = true := by decide +kernel

example : NoCompiler.ISA.AArch64.Lowering.checkIndirect (.ret (.gpr 30)) (.gpr 29) 0x1000 = false := by decide +kernel

#print axioms NoCompiler.ISA.AArch64.Lowering.checkIndirect_sound

end TypedTests.A64LoweringIndirect
