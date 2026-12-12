import NoCompiler.ISA.AArch64.Lowering.BranchFlow

namespace TypedTests.A64LoweringBranch

open NoCompiler.ISA.AArch64

example :
    NoCompiler.ISA.AArch64.Lowering.checkBranch (.cbz .W32 false (.gpr 0) 8) (NoCompiler.ISA.AArch64.Lowering.testZero .W32 false (.gpr 0))
      0x1000 0x1008 0x1004 = true := by decide +kernel

example :
    NoCompiler.ISA.AArch64.Lowering.checkBranch (.tbz .W64 true (.gpr 0) 33 (-8)) (NoCompiler.ISA.AArch64.Lowering.testBit true (.gpr 0) 33)
      4 0xfffffffffffffffc 8 = true := by decide +kernel

-- A different register cannot stand in for the executed condition.
example :
    NoCompiler.ISA.AArch64.Lowering.checkBranch (.cbz .W32 false (.gpr 0) 8) (NoCompiler.ISA.AArch64.Lowering.testZero .W32 false (.gpr 1))
      0x1000 0x1008 0x1004 = false := by decide +kernel

-- Both successors are checked even if the requested taken edge is correct.
example :
    NoCompiler.ISA.AArch64.Lowering.checkBranch (.bCond .EQ 8) (NoCompiler.ISA.AArch64.Lowering.condition .EQ)
      0x1000 0x1008 0x100c = false := by decide +kernel

#print axioms NoCompiler.ISA.AArch64.Lowering.checkBranch_sound

end TypedTests.A64LoweringBranch
