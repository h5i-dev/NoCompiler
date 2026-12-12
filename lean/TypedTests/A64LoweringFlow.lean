import NoCompiler.ISA.AArch64.Lowering.Flow

namespace TypedTests.A64LoweringFlow

open NoCompiler.ISA.AArch64

example : NoCompiler.ISA.AArch64.Lowering.checkFlow .nop 0x1000 0x1004 = true := by decide +kernel

example : NoCompiler.ISA.AArch64.Lowering.checkFlow (.b (-8)) 4 0xfffffffffffffffc = true := by decide +kernel

-- A different successor and an instruction outside the transfer both fail closed.
example : NoCompiler.ISA.AArch64.Lowering.checkFlow (.b 8) 0x1000 0x1004 = false := by decide +kernel

example : NoCompiler.ISA.AArch64.Lowering.checkFlow (.br (.gpr 0)) 0x1000 0x1004 = false := by decide +kernel

#print axioms NoCompiler.ISA.AArch64.Lowering.checkFlow_sound

end TypedTests.A64LoweringFlow
