import NoCompiler
import NoCompiler.Tactic.NativeGuard

/-!
Native-default proof mode (docs/trust.md, "Proof modes"): every checker the tools evaluate with
`native_decide` must not reach a non-core `@[implemented_by]`/`@[extern]` definition, so the
compiled code is the code of the definitions the kernel sees. Each line fails the build otherwise.
-/

open NoCompiler.Tactic

-- RV64 typed: function and program checks
#nocompiler_native_guard NoCompiler.ISA.RV64.Typed.Fn.check NoCompiler.ISA.RV64.Typed.Fn.instr
  NoCompiler.ISA.RV64.Typed.Prog.check
-- AArch64 typed
#nocompiler_native_guard NoCompiler.ISA.AArch64.Typed.Fn.check NoCompiler.ISA.AArch64.Typed.Fn.instr NoCompiler.ISA.AArch64.Typed.Prog.check
-- ARMv7E-M (Thumb-2) typed
#nocompiler_native_guard NoCompiler.ISA.Armv7EM.Typed.Fn.check NoCompiler.ISA.Armv7EM.Typed.Fn.instrOk
  NoCompiler.ISA.Armv7EM.Typed.Prog.check
-- RV64 relational: path checkers with refutation tables, the split checker, the DAG checkers
#nocompiler_native_guard NoCompiler.ISA.RV64.Rel.check NoCompiler.ISA.RV64.Rel.checkV NoCompiler.ISA.RV64.Rel.checkVH
  NoCompiler.ISA.RV64.Rel.checkH NoCompiler.Rel.refCheck NoCompiler.Rel.Gen.checkWithZoneChecks
  NoCompiler.ISA.RV64.Rel.Dag.dagCheck NoCompiler.ISA.RV64.Rel.DagN.dagCheckN
  NoCompiler.ISA.RV64.Rel.DagSig.sigRegionsOk NoCompiler.ISA.RV64.Rel.DagSig.sigInputOk
-- AArch64 / ARMv7E-M relational
#nocompiler_native_guard NoCompiler.ISA.AArch64.Rel.check NoCompiler.ISA.AArch64.Rel.checkV
  NoCompiler.ISA.AArch64.Rel.checkVH NoCompiler.ISA.AArch64.Rel.Dag.dagCheckA
#nocompiler_native_guard NoCompiler.ISA.Armv7EM.Rel.check NoCompiler.ISA.Armv7EM.Rel.checkV
  NoCompiler.ISA.Armv7EM.Rel.checkVH
-- deployment: the ELF parse and binding checks of `equiv prove --scope deployment`
#nocompiler_native_guard NoCompiler.Deployment.Image.parse NoCompiler.Deployment.Image.rvBind
  NoCompiler.Deployment.Image.thumbBind NoCompiler.Deployment.parseElfWith
  NoCompiler.Deployment.Image.linuxCheck NoCompiler.Deployment.Elf.sameOutside
-- L4 / multi-region generated region checks (RV64 and AArch64)
#nocompiler_native_guard NoCompiler.Rel.refuteQuery NoCompiler.Rel.sigEntails
  NoCompiler.ISA.RV64.Rel.sigPreOk2 NoCompiler.ISA.RV64.Rel.sigWeaker
  NoCompiler.ISA.RV64.Rel.Replacement.Context.outsAll NoCompiler.ISA.RV64.Rel.Replacement.Context.regionDL
  NoCompiler.ISA.RV64.Rel.Replacement.Context.regionDR NoCompiler.Deployment.RV64.noFpR
  NoCompiler.Deployment.RV64.freePre NoCompiler.Deployment.RV64.segCovers
  NoCompiler.ISA.AArch64.Rel.checkUV NoCompiler.ISA.AArch64.Rel.typedLeafOk NoCompiler.ISA.AArch64.Rel.uniOkWith
  NoCompiler.ISA.AArch64.Rel.sigEntails NoCompiler.ISA.AArch64.Rel.sigPreOk2 NoCompiler.ISA.AArch64.Rel.sigWeaker
  NoCompiler.Deployment.AArch64.Scan.outsAll NoCompiler.Deployment.AArch64.Scan.regionDL
  NoCompiler.Deployment.AArch64.Scan.regionDR NoCompiler.Deployment.AArch64.Scan.noFpR
  NoCompiler.Deployment.AArch64.Scan.noFlagsAuxCode

-- the guard itself: an `@[implemented_by]` checker is refused
/-- error: native guard failed:
  NoCompiler.Rel.refutesSMT: @[implemented_by NoCompiler.Rel.refutesSMTImpl] -/
#guard_msgs in #nocompiler_native_guard NoCompiler.Rel.refutesSMT

-- … also when it is reached only through another definition (`decInfer` uses `refutesSMT`)
/-- error: native guard failed:
  NoCompiler.Rel.refutesSMT: @[implemented_by NoCompiler.Rel.refutesSMTImpl] -/
#guard_msgs in #nocompiler_native_guard NoCompiler.Rel.decInfer
