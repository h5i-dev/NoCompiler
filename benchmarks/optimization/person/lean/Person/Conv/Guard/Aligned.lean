import Person.Conv.Guard.Code

/-! # The guard harness's check: every pointer aligned and the guard's result 0 (the Lean check takes ~5 min) -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option nocompiler.native true

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

theorem rel_ok_Al : check codeL DL eL codeR DR eR certAl = true := by nocompiler_kernel

theorem partial_equiv_Al : PartialEquiv codeL DL eL codeR DR eR certAl.Pre certAl.obs :=
  (check_soundU rel_ok_Al).noUni (by native_decide)

end Person.ConvGuard
