import NoCompiler.ISA.AArch64.Typed.Checker

open NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed NoCompiler.ISA.AArch64.Lowering

example : checkScalar (.bl 128) = true := by decide

example : checkScalar (.blr (.gpr 30)) = true := by decide

example : checkScalar (.blr .xzr) = true := by decide

example : checkSimdShape (.fmovGprVec true 1 0 6 1 0) = true := by decide

example : checkSimdShape (.fpFixedConv false 0 3 0 63 1 0) = true := by decide

example : checkSimdShape (.simdInsDup false false 1 7 1 0) = true := by decide

example : NoCompiler.ISA.AArch64.Typed.Fn.simdRuns (.fmovGprVec false 3 0 6 1 0) = false := by decide

example : checkSimdShape (.simdImmShift false false 0 0 1 0 0) = false := by decide

example : checkExtTransfer (.dot { q := true, unsigned := false, rd := 0, rn := 1, rm := 2, index := none }) = true :=
  by decide

#print axioms NoCompiler.ISA.AArch64.Lowering.checkMixed_sound
#print axioms NoCompiler.ISA.AArch64.Lowering.checkExtTransfer_sound
