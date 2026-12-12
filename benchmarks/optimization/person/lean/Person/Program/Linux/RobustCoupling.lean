import Person.Program.Linux.RobustEntry
import NoCompiler.Deployment.Linux.RobustList

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
set_option maxRecDepth 10000

private abbrev OS := NoCompiler.Deployment.Linux.RobustList.Registered NoCompiler.Deployment.Linux.LPSStartup.OS

private abbrev previousReply :=
  withWrite (fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm)
    (NoCompiler.Deployment.Linux.AnonymousMmap.extend NoCompiler.Deployment.Linux.LPSStartup.Request)

abbrev robustRequest := NoCompiler.Deployment.Linux.RobustList.request previousReply

def robustMachine (img : NoCompiler.ISA.RV64.Mixed.Image) (pick : Selector OS) :
    Config OS → Result OS → Prop :=
  SequentialFence img (fun os => os.base.vm.canFetch)
    (Step img (fun os => os.base.vm.perm) (fun os => os.base.vm.canFetch)
      (Resolved robustRequest pick))

/-- For the exact startup replay with TID 1, either ELF's registered
robust-list head is at the same offset in its own allocated TLS storage. -/
theorem robust_registration_coupling (candidate : Bool)
    {s : NoCompiler.ISA.RV64.Mixed.State} {l r : OS} {out : Outcome OS}
    (arrived : robustWalk candidate 1 = some s)
    (selected : robustRequest l s.integer out) :
    ∃ t, robustWalk (!candidate) 1 = some t ∧
      out = .returned { l with head := some (breakBase candidate + 0xe0) }
        ⟨0, [], [], [], []⟩ [] ∧
      robustRequest r t.integer
        (.returned { r with head := some (breakBase (!candidate) + 0xe0) } ⟨0, [], [], [], []⟩ []) := by
  obtain ⟨u, found, args⟩ := robust_profile candidate
  have same := Option.some.inj (arrived.symm.trans found)
  subst u
  obtain ⟨t, found', args'⟩ := robust_profile (!candidate)
  have parts := NoCompiler.Deployment.Linux.RobustList.paired_registration (r := r)
    (congrArg Prod.fst args) (congrArg Prod.fst args')
    (congrArg (·.2.2.1) args) (congrArg (·.2.2.1) args') selected
  have lhead : s.integer.reg Reg.a0 = breakBase candidate + 0xe0 := congrArg (·.2.1) args
  have rhead : t.integer.reg Reg.a0 = breakBase (!candidate) + 0xe0 := congrArg (·.2.1) args'
  exact ⟨t, found', lhead ▸ parts.1, rhead ▸ parts.2⟩

/-- Lift a checked startup execution under the same choices for all
previous syscalls. Only the robust-list syscall acquires a new response. -/
theorem lift_startup_to_robust {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s : NoCompiler.ISA.RV64.Mixed.State} (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer =
      secondResponse candidate true)
    (tid : tidWalk candidate = some s)
    (selected : pick (afterGrowth candidate).os s.integer =
      tidReply (afterGrowth candidate).os 1)
    {u : NoCompiler.ISA.RV64.Mixed.State} (reached : robustWalk candidate 1 = some u) :
    let out : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨u, {(afterGrowth candidate).os with tid := some 1}⟩
    Core.Steps (Execution.step (robustMachine (image candidate) (NoCompiler.Deployment.Linux.RobustList.resolver pick)))
      Execution.running (.current (NoCompiler.Deployment.Linux.RobustList.attach none (initial candidate)))
      (.current (NoCompiler.Deployment.Linux.RobustList.attach none out)) ∧
    (image candidate).fetch u.integer.pc = some (.ordinary, 0x73) ∧
    u.integer.exit = none := by
  have before := boot_through_tid valid growth tid (by decide) selected
  rw [robustWalk, tid] at reached
  obtain ⟨path, fetched, live⟩ := walk_sound (choose := fun _ _ => .fault) 80 reached
  have complete := before.trans (hardware_path_to_io path live)
  refine ⟨NoCompiler.Deployment.Linux.RobustList.lift_prefix (fun c d edge => ?_) complete, fetched, live⟩
  apply NoCompiler.Deployment.Linux.RobustList.lift_next (oldRegistration := ?_) none edge
  intro os state out number reply
  exact robust_reply_declined number reply

theorem robust_return_step {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {c : Config OS} (reached : robustWalk candidate 1 = some c.cpu)
    (fetched : (image candidate).fetch c.cpu.integer.pc = some (.ordinary, 0x73))
    (live : c.cpu.integer.exit = none)
    (os : c.os.base = {(afterGrowth candidate).os with tid := some 1}) :
    let registered := { c.os with head := some (breakBase candidate + 0xe0) }
    let result := applyOutcome c (.returned registered ⟨0, [], [], [], []⟩ [])
    robustMachine (image candidate) (NoCompiler.Deployment.Linux.RobustList.resolver pick) c result := by
  obtain ⟨u, found, args⟩ := robust_profile candidate
  have same := Option.some.inj (reached.symm.trans found)
  subst u
  have pc : c.cpu.integer.pc = 0xd002a := congrArg (·.2.2.2) args
  have number : c.cpu.integer.reg Reg.a7 = NoCompiler.Deployment.Linux.RobustList.syscallNumber := congrArg Prod.fst args
  have size : c.cpu.integer.reg Reg.a1 = 24 := congrArg (·.2.2.1) args
  have head : c.cpu.integer.reg Reg.a0 = breakBase candidate + 0xe0 := congrArg (·.2.1) args
  have permitted : c.os.base.vm.canFetch c.cpu.integer.pc .ordinary := by
    have execEq :=
      congrArg (fun o : NoCompiler.Deployment.Linux.LPSStartup.OS => o.vm.execRegions) os
    unfold NoCompiler.Deployment.Linux.Brk.VM.canFetch
    rw [execEq]
    change ∃ r ∈ (initial candidate).os.vm.execRegions, r.covers c.cpu.integer.pc 4
    apply executable (candidate := candidate) (pc := c.cpu.integer.pc) (w := .ordinary)
    rw [pc]
    decide
  have selected : NoCompiler.Deployment.Linux.RobustList.resolver pick c.os c.cpu.integer =
      .returned { c.os with head := some (breakBase candidate + 0xe0) } ⟨0, [], [], [], []⟩ [] := by
    rw [NoCompiler.Deployment.Linux.RobustList.resolver, ite_eq_left number, NoCompiler.Deployment.Linux.RobustList.valid_registration size, head]
  have edge := Step.syscall (img := image candidate)
    (perm := fun os : OS => os.base.vm.perm) (canFetch := fun os => os.base.vm.canFetch)
    (syscall := Resolved robustRequest (NoCompiler.Deployment.Linux.RobustList.resolver pick))
    (c := c) fetched permitted live
    ⟨selected.symm, (NoCompiler.Deployment.Linux.RobustList.request_at_registration number).mpr (by
      rw [NoCompiler.Deployment.Linux.RobustList.valid_registration size, head])⟩
  exact .other (step_not_fence edge) edge

theorem boot_through_robust {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s u : NoCompiler.ISA.RV64.Mixed.State} (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer =
      secondResponse candidate true)
    (tid : tidWalk candidate = some s)
    (selected : pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os 1)
    (reached : robustWalk candidate 1 = some u) :
    let c := NoCompiler.Deployment.Linux.RobustList.attach none (⟨u, {(afterGrowth candidate).os with tid := some 1}⟩ :
      Config NoCompiler.Deployment.Linux.LPSStartup.OS)
    let result := applyOutcome c
      (.returned { c.os with head := some (breakBase candidate + 0xe0) } ⟨0, [], [], [], []⟩ [])
    Core.Steps (Execution.step (robustMachine (image candidate) (NoCompiler.Deployment.Linux.RobustList.resolver pick)))
      Execution.running (.current (NoCompiler.Deployment.Linux.RobustList.attach none (initial candidate)))
      (Execution.follow c result) := by
  obtain ⟨before, fetched, live⟩ := lift_startup_to_robust valid growth tid selected reached
  exact before.trans (.step live (.take live (robust_return_step reached fetched live rfl)) (.refl _))

#print axioms boot_through_robust
#print axioms robust_return_step
#print axioms lift_startup_to_robust
#print axioms robust_registration_coupling

end Person.Program.Linux.TLSBoot
