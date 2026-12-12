import Person.Program.Linux.RobustCoupling
import NoCompiler.Deployment.Linux.StackLimit

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

/-- Replay from the successful robust-list registration to the next kernel
boundary, using the VM permissions established by the preceding brk. -/
noncomputable def limitWalk (candidate : Bool) : Option NoCompiler.ISA.RV64.Mixed.State := do
  let s ← robustWalk candidate 1
  let os := {(afterGrowth candidate).os with tid := some 1}
  walk candidate os (.ordinary, 0x73) 1000 {s with integer := s.integer.sysRet 0}

def limitArgs (s : NoCompiler.ISA.RV64.Mixed.State) : Word × Word × Word × Word × Word :=
  (s.integer.reg 17, s.integer.reg 10, s.integer.reg 11, s.integer.reg 12, s.integer.pc)

private noncomputable def outputOK (candidate : Bool) (s : NoCompiler.ISA.RV64.Mixed.State) : Bool :=
  s.integer.reg 13 != 0 &&
  (List.range 16).all fun i =>
    (afterGrowth candidate).os.vm.perm.wr.any fun r =>
      decide (((s.integer.reg 13 + BitVec.ofNat 64 i) - r.base).toNat < r.size)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 7000000 in
set_option Elab.async false in
theorem limit_profile (candidate : Bool) :
    ∃ s, limitWalk candidate = some s ∧ s.integer.pc = 0xcd062 ∧ NoCompiler.Deployment.Linux.StackLimit.Query s.integer ∧
      s.integer.reg 13 ≠ 0 ∧ (afterGrowth candidate).os.vm.perm.canWrite (s.integer.reg 13) 16 := by
  have checked : (limitWalk candidate).map (fun s => (limitArgs s, outputOK candidate s)) =
      some ((261, 0, 3, 0, 0xcd062), true) := by
    cases candidate <;> decide +kernel
  obtain ⟨s, reached, checks⟩ := Option.map_eq_some_iff.mp checked
  have args := congrArg Prod.fst checks
  have good := congrArg Prod.snd checks
  obtain ⟨nonzero, write⟩ := Bool.and_eq_true_iff.mp good
  refine ⟨s, reached, congrArg (·.2.2.2.2) args, ⟨congrArg Prod.fst args, congrArg (·.2.1) args,
    congrArg (·.2.2.1) args, congrArg (·.2.2.2.1) args⟩, bne_iff_ne.mp nonzero, ?_⟩
  intro i range
  obtain ⟨r, present, inside⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp write i (List.mem_range.mpr range))
  exact ⟨r, present, of_decide_eq_true inside⟩

/-- The two ELF queries accept the same stack limit input and each
has permission for its own 16-byte result. -/
theorem limit_reply (candidate : Bool) (limit : NoCompiler.Deployment.Linux.StackLimit.Limit) :
    ∃ s, limitWalk candidate = some s ∧
      let os := (afterGrowth candidate).os
      NoCompiler.Deployment.Linux.StackLimit.Call (fun _ : NoCompiler.Deployment.Linux.LPSStartup.OS => limit) (fun o => o.vm.perm)
        os s.integer (.returned os (NoCompiler.Deployment.Linux.StackLimit.output limit (s.integer.reg 13)) []) := by
  obtain ⟨s, reached, _, query, address, writable⟩ := limit_profile candidate
  exact ⟨s, reached, .copy query address writable⟩

#print axioms limit_profile
#print axioms limit_reply

end Person.Program.Linux.TLSBoot
