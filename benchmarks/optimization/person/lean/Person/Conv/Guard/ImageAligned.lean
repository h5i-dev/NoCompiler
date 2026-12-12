import Person.Conv.Guard.ImageCode
open NoCompiler.ISA.RV64.Rel

/-! # The guard's check at the image's addresses: every pointer aligned and the guard's result 0 (the Lean check takes ~5 min) -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option nocompiler.native true

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

theorem rel_ok_AlI : check codeI DI eI codeA DA eA certAlI = true := by nocompiler_kernel

theorem partial_equiv_AlI : PartialEquiv codeI DI eI codeA DA eA certAlI.Pre certAlI.obs :=
  (check_soundU rel_ok_AlI).noUni (by native_decide)

end Person.ConvGuard
