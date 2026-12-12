import RelTests.Deployment.MemoryChecks
open NoCompiler.ISA.AArch64

namespace NoCompiler.Deployment.Fixtures.Memory

open Arm64 NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed

set_option maxRecDepth 32000

private def armMemcpyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "aarch64-memcpy-right.elf"
    else deployment_elf "aarch64-memcpy-left.elf"
  (parseElfWith LinuxA64.pageRules 183 bytes).getD (if extra then armRight else armLeft)

private theorem armMemcpyBound (extra : Bool) :
    codeCheck (armMemcpyElf extra) (if extra then armMemcpyR else armMemcpyL) = true := by cases extra <;> decide +kernel

private def armMemcpyEntry (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (src dst count link : Word) : Arm64.State :=
  let s := LinuxA64.initial (armMemcpyElf extra) input choice
  let s := s.writeReg64 (.gpr 0) dst
  let s := s.writeReg64 (.gpr 1) src
  let s := s.writeReg64 (.gpr 2) count
  s.writeReg64 (.gpr 30) link

private def armMemcpyRightTyped : NoCompiler.ISA.AArch64.Typed.Fn :=
  let sig := memcpySig 0 1 2
  let regVar := NoCompiler.ISA.AArch64.Typed.keptRegs.zipIdx.map fun (r, i) => (r, 10+i)
  let kept := regVar.map fun (r,v) => (r, Logic.IExpr.var v)
  let done : NoCompiler.ISA.AArch64.Typed.Ty := { regs := kept ++ [(0,.var 0)], facts := [] }
  let entry := { done with regs := done.regs ++ [(1,.var 1),(2,.var 2)] }
  let start := { entry with regs := (3,.var 0) :: entry.regs }
  let k : Logic.IExpr := .var 3
  let offset := (Logic.IExpr.var 2).sub k
  let src := (Logic.IExpr.var 1).add offset
  let dst := (Logic.IExpr.var 0).add offset
  let loop (sp dp n : Logic.IExpr) : NoCompiler.ISA.AArch64.Typed.Ty :=
    { done with
      regs := done.regs ++ [(1,sp),(2,n),(3,dp)]
      facts := [.le (.lit 1) k,.le k (.var 2)] }
  let nextSrc := src.add (.lit 1)
  let nextDst := dst.add (.lit 1)
  { sig := sig, entry := rightBase, size := 9, regVar := regVar, fresh := 32,
    loops := [{ head := 2,last := 7,vars := [3],meas := k }],
    types := [(0,entry),(1,start),(2,loop src dst k),(3,loop src dst k),(4,loop src dst k),
      (5,loop nextSrc dst k),(6,loop nextSrc nextDst k),(7,loop nextSrc nextDst (k.sub (.lit 1))),(8,done)] }

private theorem armMemcpyRightSafe (T : Typed.TokEnv) :
    NoCompiler.ISA.AArch64.Typed.Meets armMemcpyR (body armMemcpyR) rightBase T armMemcpyRightTyped.sig :=
  NoCompiler.ISA.AArch64.Typed.Fn.check_sound armMemcpyRightTyped armMemcpyR T (by decide +kernel)

/-- Variable-length AArch64 copy, using the existing relational certificate
to establish the right effect at its own loaded layout. -/
private def armMemcpyLeftTyped : NoCompiler.ISA.AArch64.Typed.Fn := { armMemcpyRightTyped with entry := leftBase }

private theorem armMemcpyLeftSafe (T : Typed.TokEnv) :
    NoCompiler.ISA.AArch64.Typed.Meets armMemcpyL (body armMemcpyL) leftBase T armMemcpyLeftTyped.sig :=
  NoCompiler.ISA.AArch64.Typed.Fn.check_sound armMemcpyLeftTyped armMemcpyL T (by decide +kernel)

set_option maxHeartbeats 0 in
theorem armMemcpyIndependent (inputL inputR : Linux.Input) (left right : LinuxA64.Choice)
    (_legalL : (LinuxA64.target testPolicy (armMemcpyElf false)).legal inputL left)
    (_legalR : (LinuxA64.target testPolicy (armMemcpyElf true)).legal inputR right)
    (srcL srcR dstL dstR count linkL linkR : Word)
    {svc : Arm64.State → Arm64.State} (handler : NoCompiler.ISA.AArch64.Adequacy.HandlerOk svc)
    (T : Typed.TokEnv) (argsL argsR : Logic.Val × Typed.TokFp) (W : NoCompiler.ISA.RV64.Rel.RegionPair.CopyWindows) (ρ : Rel.Env) :
    let sL := armMemcpyEntry false inputL left srcL dstL count linkL
    let sR := armMemcpyEntry true inputR right srcR dstR count linkR
    let PL := (NoCompiler.ISA.AArch64.Typed.Sig.spec armMemcpyLeftTyped.sig T).perm argsL sL
    let PR := (NoCompiler.ISA.AArch64.Typed.Sig.spec armMemcpyRightTyped.sig T).perm argsR sR
    Linux.GrantFits (armMemcpyElf false) left.toLayout PL →
    Linux.GrantFits (armMemcpyElf true) right.toLayout PR →
    NoCompiler.ISA.AArch64.Entry (body armMemcpyL) leftBase sL → NoCompiler.ISA.AArch64.Typed.Sig.Pre armMemcpyLeftTyped.sig T argsL.1 argsL.2 sL →
    NoCompiler.ISA.AArch64.Entry (body armMemcpyR) rightBase sR → NoCompiler.ISA.AArch64.Typed.Sig.Pre armMemcpyRightTyped.sig T argsR.1 argsR.2 sR →
    NoCompiler.Rel.Gen.Ctx (M := NoCompiler.ISA.AArch64.Rel.mach) NoCompiler.ISA.AArch64.Rel.isa ρ sL (body armMemcpyL) (body armMemcpyR) 9 (NoCompiler.ISA.AArch64.mem sR) →
    NoCompiler.Rel.Gen.Rep NoCompiler.ISA.AArch64.Rel.mach NoCompiler.ISA.AArch64.Rel.isa.ra ρ (Rel.entrySide leftBase) sL →
    NoCompiler.Rel.Gen.Rep NoCompiler.ISA.AArch64.Rel.mach NoCompiler.ISA.AArch64.Rel.isa.ra ρ (splitMemcpyEntry armMemcpySplit 0 1 2 30) sR →
    (Rel.factsPath armMemcpySplit.pre).Holds ρ →
    armCopyLoop.Stable W ρ → W.source (NoCompiler.ISA.AArch64.mem sL) (NoCompiler.ISA.AArch64.mem sR) →
    ρ.m 1 = NoCompiler.ISA.AArch64.mem sL → ρ.m 2 = NoCompiler.ISA.AArch64.mem sR → ρ.w 32 = ρ.w 2 →
    ∀ l r, NoCompiler.ISA.AArch64.HwRun svc (body armMemcpyL) sL l → NoCompiler.ISA.AArch64.HwRun svc (body armMemcpyR) sR r →
      ¬ InD (body armMemcpyL) l → ¬ InD (body armMemcpyR) r →
      memcpyObservation W (NoCompiler.ISA.AArch64.mem sL) (NoCompiler.ISA.AArch64.mem sR) (NoCompiler.ISA.AArch64.mem l) (NoCompiler.ISA.AArch64.mem r) (NoCompiler.ISA.AArch64.reg l 0) (NoCompiler.ISA.AArch64.reg r 0) := by
  intro sL sR PL PR fitsL fitsR entryL preL entryR preR ctx repL repR pre stable source
    leftAlias rightAlias remaining l r runL runR endL endR
  have protectionL := deploymentCodeProtected (armMemcpyBound false) fitsL
  have protectionR := deploymentCodeProtected (armMemcpyBound true) fitsR
  have safeL := armMemcpyLeftSafe T argsL sL entryL preL
    (LinuxA64.mapped (fun _ h => fitsL.pageReadable h) (fun _ h => fitsL.pageWritable h)) protectionL
  have safeR := armMemcpyRightSafe T argsR sR entryR preR
    (LinuxA64.mapped (fun _ h => fitsR.pageReadable h) (fun _ h => fitsR.pageWritable h)) protectionR
  have relL := armRunOfHardware handler safeL (LinuxA64.loaded (armMemcpyBound false) inputL left.toLayout)
    protectionL runL endL
  have relR := armRunOfHardware handler safeR (LinuxA64.loaded (armMemcpyBound true) inputR right.toLayout)
    protectionR runR endR
  obtain ⟨memL, memR⟩ := ctx.entryMemory (by decide)
  have inv := armCopyLoop.enter stable
    (show W.source (ρ.m armCopyLoop.entryL) (ρ.m armCopyLoop.entryR) by
      change W.source (ρ.m 0) (ρ.m 9)
      rwa [memL, memR])
    (leftAlias.trans memL.symm) (rightAlias.trans memR.symm) remaining
  exact armMemcpySplitSound ctx repL repR pre inv relL relR

end NoCompiler.Deployment.Fixtures.Memory
