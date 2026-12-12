import Person.Program.Linux.LimitRoute

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
set_option maxRecDepth 10000

private abbrev OS := NoCompiler.Deployment.Linux.RobustList.Registered NoCompiler.Deployment.Linux.LPSStartup.OS

private def permissions (os : OS) : Perm := os.base.vm.perm

noncomputable def limitResolver (limit : NoCompiler.Deployment.Linux.StackLimit.Limit) (pick : Selector OS) : Selector OS :=
  fun os s => by
    classical
    exact if NoCompiler.Deployment.Linux.StackLimit.Query s then
      if s.reg 13 = 0 then .returned os ⟨0, [], [], [], []⟩ []
      else .returned os (NoCompiler.Deployment.Linux.StackLimit.output limit (s.reg 13)) []
    else pick os s

def limitMachine (limit : NoCompiler.Deployment.Linux.StackLimit.Limit) (img : NoCompiler.ISA.RV64.Mixed.Image) (pick : Selector OS) :
    Config OS → Result OS → Prop :=
  SequentialFence img (fun os => os.base.vm.canFetch)
    (Step img permissions (fun os => os.base.vm.canFetch)
      (Resolved (NoCompiler.Deployment.Linux.StackLimit.request (fun _ => limit) permissions robustRequest)
        (limitResolver limit pick)))

private theorem old_declines_limit {os : OS} {s : State} {out : Outcome OS}
    (query : NoCompiler.Deployment.Linux.StackLimit.Query s) (old : robustRequest os s out) :
    out = .unsupported 261 := by
  have number := query.1
  have notRobust : s.reg Reg.a7 ≠ NoCompiler.Deployment.Linux.RobustList.syscallNumber := by
    rw [number]
    decide
  unfold robustRequest NoCompiler.Deployment.Linux.RobustList.request at old
  rw [ite_eq_right notRobust] at old
  obtain ⟨out', response, rfl⟩ := old
  have result : out' = .unsupported 261 := by
    rcases response with write | ⟨_, map | ⟨_, other⟩⟩
    · cases write <;> simp_all [sysWrite]
    · cases map with
      | failure map | success map _ =>
        exact ((by decide : (261 : Word) ≠ 222) (number.symm.trans map.1)).elim
    · cases other with
      | brk call => cases call <;> simp_all
      | brkUnsupported _ _ | tidKnown _ _ | tidAssigned _ _ _ | exit _ => simp_all
      | unsupported => rw [number]
  subst out'
  rfl

private theorem returning_prefix {limit : NoCompiler.Deployment.Linux.StackLimit.Limit} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {pick : Selector OS} {s t : Execution OS}
    (path : Core.Steps (Execution.step (robustMachine img pick)) Execution.running s t)
    (atEnd : t.running) :
    Core.Steps (Execution.step (limitMachine limit img pick)) Execution.running s t := by
  induction path with
  | refl => exact .refl _
  | step live edge tail ih =>
    have stopped {c : Config OS} {why : Stop} {finish : Execution OS}
        (rest : Core.Steps (Execution.step (robustMachine img pick)) Execution.running
          (.stopped c why) finish) (running : finish.running) : False := by
      cases rest with
      | refl => exact running.elim
      | step impossible => exact impossible.elim
    cases edge with
    | stuck => exact (stopped tail atEnd).elim
    | @take c _ active edge =>
      cases edge with
      | fence inst exec running =>
        exact .step live (.take active (.fence inst exec running)) (ih atEnd)
      | other ordinary step =>
        cases step with
        | hardware fetch exec decoded supported step =>
          exact .step live (.take active (.other ordinary (.hardware fetch exec decoded supported step)))
            (ih atEnd)
        | @syscall out fetch exec running allowed =>
          by_cases query : NoCompiler.Deployment.Linux.StackLimit.Query c.cpu.integer
          · have terminal := old_declines_limit query allowed.2
            subst out
            exact (stopped tail atEnd).elim
          · have resolved : Resolved (NoCompiler.Deployment.Linux.StackLimit.request (fun _ => limit) permissions robustRequest)
                (limitResolver limit pick) c.os c.cpu.integer out :=
              ⟨by simp only [limitResolver, ite_eq_right query]; exact allowed.1,
                .inr ⟨query, allowed.2⟩⟩
            exact .step live (.take active (.other ordinary (.syscall fetch exec running resolved)))
              (ih atEnd)

/-- Execute a query from the checked callsite. The chosen stack-limit
pair is an input to the execution profile. -/
theorem boot_through_limit {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s u v : NoCompiler.ISA.RV64.Mixed.State} (limits : NoCompiler.Deployment.Linux.StackLimit.Limit) (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer =
      secondResponse candidate true)
    (tid : tidWalk candidate = some s)
    (selected : pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os 1)
    (robust : robustWalk candidate 1 = some u) (atLimit : limitWalk candidate = some v) :
    let os := {(afterGrowth candidate).os with tid := some 1}
    let c := NoCompiler.Deployment.Linux.RobustList.attach (some (breakBase candidate + 0xe0)) (⟨v, os⟩ : Config NoCompiler.Deployment.Linux.LPSStartup.OS)
    let reply := .returned c.os (NoCompiler.Deployment.Linux.StackLimit.output limits (v.integer.reg 13)) []
    Core.Steps (Execution.step (limitMachine limits (image candidate) (NoCompiler.Deployment.Linux.RobustList.resolver pick)))
      Execution.running (.current (NoCompiler.Deployment.Linux.RobustList.attach none (initial candidate)))
      (Execution.follow c (applyOutcome c reply)) := by
  obtain ⟨before, fetched, alive⟩ := boot_to_limit valid growth tid selected robust atLimit
  obtain ⟨u', found, pc, query, nonnull, writable⟩ := limit_profile candidate
  have same := Option.some.inj (atLimit.symm.trans found)
  subst u'
  let c := NoCompiler.Deployment.Linux.RobustList.attach (some (breakBase candidate + 0xe0))
    (⟨v, {(afterGrowth candidate).os with tid := some 1}⟩ : Config NoCompiler.Deployment.Linux.LPSStartup.OS)
  have executableHere : c.os.base.vm.canFetch v.integer.pc .ordinary := by
    change (initial candidate).os.vm.canFetch v.integer.pc .ordinary
    apply executable (candidate := candidate)
    rw [pc]
    decide
  let reply : Outcome OS := .returned c.os (NoCompiler.Deployment.Linux.StackLimit.output limits (v.integer.reg 13)) []
  have resolved : Resolved (NoCompiler.Deployment.Linux.StackLimit.request (fun _ => limits) permissions robustRequest)
      (limitResolver limits (NoCompiler.Deployment.Linux.RobustList.resolver pick)) c.os v.integer reply :=
    ⟨by simp only [reply, limitResolver, ite_eq_left query, ite_eq_right nonnull],
      .inl (.copy query nonnull writable)⟩
  have edge := Step.syscall (img := image candidate) (perm := permissions)
    (canFetch := fun os => os.base.vm.canFetch)
    (c := c) fetched executableHere alive resolved
  exact (returning_prefix before alive).trans
    (.step alive (.take alive (.other (step_not_fence edge) edge)) (.refl _))

#print axioms boot_through_limit

end Person.Program.Linux.TLSBoot
