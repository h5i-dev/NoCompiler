import Person.Conv.Guard.ImageCode
open NoCompiler.ISA.RV64.Rel

/-! # The guard's check at the image's addresses: some pointer misaligned: the guard returns 0 at its first branch -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option nocompiler.native true

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

theorem rel_ok_MisI : check codeI DI eI codeA DA eA certMisI = true := by nocompiler_kernel

theorem partial_equiv_MisI : PartialEquiv codeI DI eI codeA DA eA certMisI.Pre certMisI.obs :=
  (check_soundU rel_ok_MisI).noUni (by native_decide)

theorem runs_MisI : runsWith (decArithWith (refutesT runMisI.table runMisI.search)) codeI DI eI runMisI =
    true := by native_decide

end Person.ConvGuard
