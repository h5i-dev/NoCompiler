import Person.Program.Linux.LimitProcess
import NoCompiler.Deployment.Linux.Readlink

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

def bootStackLimit : NoCompiler.Deployment.Linux.StackLimit.Limit := ⟨0x800000, 0xffffffffffffffff, by decide⟩

noncomputable def readlinkWalk (candidate : Bool) : Option NoCompiler.ISA.RV64.Mixed.State := do
  let s ← limitWalk candidate
  let os := {(afterGrowth candidate).os with tid := some 1}
  let post := returnState s.integer (NoCompiler.Deployment.Linux.StackLimit.output bootStackLimit (s.integer.reg 13)) []
  walk candidate os (.ordinary, 0x73) 1000 {s with integer := post}

def readlinkArgs (s : NoCompiler.ISA.RV64.Mixed.State) : Word × Word × Word × Word × List Byte :=
  (s.integer.pc, s.integer.reg 17, s.integer.reg 10, s.integer.reg 13,
    readBytes s.integer.mem (s.integer.reg 11) 15)

def selfExeName : List Byte := [47, 112, 114, 111, 99, 47, 115, 101, 108, 102, 47, 101, 120, 101]

def selfExePath : List Byte := selfExeName ++ [0]

private noncomputable def checkedAccess (candidate : Bool) (s : NoCompiler.ISA.RV64.Mixed.State) : Bool :=
  let p := (afterGrowth candidate).os.vm.perm
  (p.rd ++ p.wr).any (fun r => decide (((s.integer.reg 11 - r.base).toNat + 15) ≤ r.size)) &&
  p.wr.any (fun r => decide (((s.integer.reg 12 - r.base).toNat + 4096) ≤ r.size))

set_option synthInstance.maxSize 512 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option Elab.async false in
theorem readlink_profile (candidate : Bool) :
    ∃ s, readlinkWalk candidate = some s ∧
      readlinkArgs s = (0xd64f4, 78, -(100 : Word), 4096, selfExePath) ∧
      NoCompiler.Deployment.Linux.Readlink.Path (afterGrowth candidate).os.vm.perm s.integer selfExeName ∧
      (afterGrowth candidate).os.vm.perm.canWrite (s.integer.reg 12) 4096 := by
  have checked : (readlinkWalk candidate).map (fun s => (readlinkArgs s, checkedAccess candidate s)) =
      some ((0xd64f4, 78, -(100 : Word), 4096, selfExePath), true) := by
    cases candidate <;> decide +kernel
  obtain ⟨s, found, facts⟩ := Option.map_eq_some_iff.mp checked
  have args := congrArg Prod.fst facts
  have access : checkedAccess candidate s = true := congrArg Prod.snd facts
  obtain ⟨read, write⟩ := Bool.and_eq_true_iff.mp access
  obtain ⟨src, readable, srcFits⟩ := List.any_eq_true.mp read
  obtain ⟨dst, writable, dstFits⟩ := List.any_eq_true.mp write
  refine ⟨s, found, args, ⟨by decide, by decide, ?_, congrArg (·.2.2.2.2) args⟩, ?_⟩
  · exact Machine.Perm.canRead_of_covers readable (of_decide_eq_true srcFits)
  · exact Machine.Perm.canWrite_of_covers writable (of_decide_eq_true dstFits)

#print axioms readlink_profile

end Person.Program.Linux.TLSBoot
