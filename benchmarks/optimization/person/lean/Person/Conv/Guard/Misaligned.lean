import Person.Conv.Guard.Code

/-! # The guard harness's check: some pointer misaligned: the guard returns 0 at its first branch -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option nocompiler.native true

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

theorem rel_ok_Mis : check codeL DL eL codeR DR eR certMis = true := by nocompiler_kernel

theorem partial_equiv_Mis : PartialEquiv codeL DL eL codeR DR eR certMis.Pre certMis.obs :=
  (check_soundU rel_ok_Mis).noUni (by native_decide)

end Person.ConvGuard
