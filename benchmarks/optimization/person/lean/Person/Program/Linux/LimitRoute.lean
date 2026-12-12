import Person.Program.Linux.LimitEntry

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

/-- The existing startup certificate and the checked hardware replay
compose at the robust-list return in the registration-aware model. -/
theorem boot_to_limit {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s u v : NoCompiler.ISA.RV64.Mixed.State} (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer =
      secondResponse candidate true)
    (tid : tidWalk candidate = some s)
    (selected : pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os 1)
    (robust : robustWalk candidate 1 = some u) (limit : limitWalk candidate = some v) :
    let os := {(afterGrowth candidate).os with tid := some 1}
    let c := NoCompiler.Deployment.Linux.RobustList.attach (some (breakBase candidate + 0xe0)) (⟨v, os⟩ : Config NoCompiler.Deployment.Linux.LPSStartup.OS)
    Core.Steps (Execution.step (robustMachine (image candidate) (NoCompiler.Deployment.Linux.RobustList.resolver pick)))
      Execution.running (.current (NoCompiler.Deployment.Linux.RobustList.attach none (initial candidate))) (.current c) ∧
    (image candidate).fetch v.integer.pc = some (.ordinary, 0x73) ∧ v.integer.exit = none := by
  have boot := boot_through_robust valid growth tid selected robust
  have ret (state : State) : returnState state ⟨0, [], [], [], []⟩ [] = state.sysRet 0 := by
    cases state
    simp [returnState, Effects.apply, State.setMem, State.sysRet, State.setPc, State.setReg,
      show Reg.a0 ≠ 0 by decide]
  simp only [applyOutcome, Execution.follow, ret] at boot
  rw [limitWalk, robust] at limit
  obtain ⟨body, fetched, live⟩ := walk_sound (choose := fun _ _ => .fault) 1000 limit
  have io := hardware_path_to_io (pick := pick) body live
  refine ⟨boot.trans (NoCompiler.Deployment.Linux.RobustList.lift_prefix (fun c d edge => ?_) io), fetched, live⟩
  apply NoCompiler.Deployment.Linux.RobustList.lift_next (oldRegistration := ?_) _ edge
  intro os state out number reply
  exact robust_reply_declined number reply

#print axioms boot_to_limit

end Person.Program.Linux.TLSBoot
