import NoCompiler.ISA.AArch64.Lowering.VectorAccessFlow

open NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Lowering
open NoCompiler.Machine

example : checkVectorMemory 0 (.ldrSimd .Q128 31 (.PostIndex .sp 16)) = true := by decide

example : checkVectorMemory 0 (.stpSimd .D64 8 9 (.PreIndex .sp (-16))) = true := by decide

example : checkVectorMemory 0 (.simdLdSt1Multi true true 0 4 (.gpr 0) true 31 30) = true := by decide

example : checkVectorMemory 0 (.simdLd1r true 2 (.gpr 0) true 31 1) = true := by decide

example : (groupTransfer false 8).check (loadVec .Q128 0 0) 0 (· == 8) = false := by decide

example : (groupTransfer true 16).check (loadVec .Q128 0 0) 0 (· == 16) = false := by decide

#print axioms NoCompiler.ISA.AArch64.Lowering.checkedVectorBlock
#print axioms NoCompiler.ISA.AArch64.Lowering.checkedVectorStructure
#print axioms NoCompiler.ISA.AArch64.Lowering.checkedReplicate
