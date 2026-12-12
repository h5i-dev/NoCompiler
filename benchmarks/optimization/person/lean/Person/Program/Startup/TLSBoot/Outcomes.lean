import Person.Program.Startup.TLSBoot.Requests
open NoCompiler.ISA.RV64

namespace Person.Program.Linux.TLSBoot

open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.Linux

set_option Elab.async false
set_option maxRecDepth 100000

def grants (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (s : State) : Prop :=
  s.reg Reg.a7 = 214 ∧ s.reg Reg.a0 ≠ 0 ∧ os.vm.startBrk ≤ s.reg Reg.a0 ∧
    os.vm.currentBrk ≠ 0 ∧ os.vm.currentBrk < s.reg Reg.a0 ∧ NoCompiler.Deployment.Linux.Brk.CanGrow os.vm (s.reg Reg.a0)

theorem grantAdmitted {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {s : State} (h : grants os s) :
    startupModel.admissible os s (grantReply os (s.reg Reg.a0)) :=
  .brk (.grow h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)

noncomputable def preferGrowth : Selector NoCompiler.Deployment.Linux.LPSStartup.OS := fun os s => by
  classical
  exact if grants os s then grantReply os (s.reg Reg.a0)
    else Classical.choose (startup_response_exists os s)

def Admitted (choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS) : Prop :=
  ∀ os s, startupModel.admissible os s (choose os s)

theorem preferGrowth_admitted : Admitted preferGrowth := by
  intro os s
  classical
  unfold preferGrowth
  split
  · exact grantAdmitted ‹_›
  · exact Classical.choose_spec (startup_response_exists os s)

noncomputable def afterGrowth (candidate : Bool) : Config NoCompiler.Deployment.Linux.LPSStartup.OS :=
  let s := secondCpu candidate
  let os := (initial candidate).os
  let result := requestAddress candidate
  let effects : Effects := ⟨result, [], NoCompiler.Deployment.Linux.Brk.growPages os.vm.currentBrk result, [], []⟩
  ⟨{s with integer := returnState s.integer effects []}, {os with vm := NoCompiler.Deployment.Linux.Brk.grant os.vm result}⟩

noncomputable def afterRefusal (candidate : Bool) : Config NoCompiler.Deployment.Linux.LPSStartup.OS :=
  let s := secondCpu candidate
  let os := (initial candidate).os
  ⟨{s with integer := s.integer.sysRet os.vm.currentBrk}, os⟩

noncomputable def growthWalk (candidate : Bool) :=
  let start := afterGrowth candidate
  walk candidate start.os (.ordinary, 0x0ff0000f) 120 start.cpu

def fenceWords (s : NoCompiler.ISA.RV64.Mixed.State) : Word × Word :=
  (s.integer.pc, read64 s.integer.mem 0x10c650)

noncomputable def refusalWalk (candidate : Bool) :=
  let start := afterRefusal candidate
  walk candidate start.os (.ordinary, 0x73) 16 start.cpu

def mmapWords (s : NoCompiler.ISA.RV64.Mixed.State) : Word × Word :=
  (s.integer.pc, s.integer.reg Reg.a7)

theorem second_shape {candidate : Bool}
    (initialChecked : (firstRequest candidate).map firstRegisters = some firstValues) :
    (secondCpu candidate).integer.reg Reg.a7 = 214 ∧
    (secondCpu candidate).integer.reg Reg.a0 = requestAddress candidate :=
  (toSecond (choose := fun os _ => queryReply os) initialChecked rfl).2.2.2

theorem secondAllowed {candidate : Bool}
    (first : (firstRequest candidate).map firstRegisters = some firstValues)
    (grow : NoCompiler.Deployment.Linux.Brk.CanGrow (initial candidate).os.vm (requestAddress candidate)) :
    startupModel.admissible (initial candidate).os (secondCpu candidate).integer
      (grantReply (initial candidate).os (requestAddress candidate)) := by
  have ⟨number, arg⟩ := second_shape first
  have h : grants (initial candidate).os (secondCpu candidate).integer := by
    refine ⟨number, ?_, ?_, ?_, ?_, arg.symm ▸ grow⟩
    all_goals try rw [arg]
    all_goals cases candidate <;> decide +kernel
  simpa only [arg] using grantAdmitted h

theorem preferredSecond {candidate : Bool}
    (first : (firstRequest candidate).map firstRegisters = some firstValues)
    (grow : NoCompiler.Deployment.Linux.Brk.CanGrow (initial candidate).os.vm (requestAddress candidate)) :
    preferGrowth (initial candidate).os (secondCpu candidate).integer =
      grantReply (initial candidate).os (requestAddress candidate) := by
  have ⟨number, arg⟩ := second_shape first
  have h : grants (initial candidate).os (secondCpu candidate).integer := by
    refine ⟨number, ?_, ?_, ?_, ?_, arg.symm ▸ grow⟩
    all_goals try rw [arg]
    all_goals cases candidate <;> decide +kernel
  simp only [preferGrowth, ite_eq_left h, arg]

theorem classifySecond {candidate : Bool} {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (first : (firstRequest candidate).map firstRegisters = some firstValues)
    (admitted : startupModel.admissible (initial candidate).os (secondCpu candidate).integer out) :
    out = grantReply (initial candidate).os (requestAddress candidate) ∨
      out = queryReply (initial candidate).os := by
  have ⟨number, arg⟩ := second_shape first
  have nonzero : (secondCpu candidate).integer.reg Reg.a0 ≠ 0 := by
    rw [arg]; cases candidate <;> decide
  have minimum : ¬ (secondCpu candidate).integer.reg Reg.a0 < (initial candidate).os.vm.startBrk := by
    rw [arg, (initialBreak candidate).2]; cases candidate <;> decide
  have covered := NoCompiler.Deployment.Linux.LPSStartup.brk_dispatch_supported (os := (initial candidate).os) number
    (.inr ⟨by rw [(initialBreak candidate).1]; cases candidate <;> decide,
      by rw [arg, (initialBreak candidate).1]; cases candidate <;> decide⟩)
  cases admitted with
  | brk call =>
    cases call with
    | query _ shape => exact (shape.elim nonzero minimum).elim
    | unchanged => exact .inr rfl
    | grow => exact .inl (by simp only [grantReply, arg]; rfl)
  | brkUnsupported num call => exact (covered _ (.brkUnsupported num call)).elim
  | tidKnown other _ | tidAssigned other _ _ =>
    rw [number] at other
    contradiction
  | exit other => rw [number] at other; rcases other with h | h <;> contradiction
  | unsupported other => exact (other.1 number).elim

private theorem secondStep {candidate : Bool} {choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (first : (firstRequest candidate).map firstRegisters = some firstValues) (valid : Admitted choose)
    (selected : choose (initial candidate).os (secondCpu candidate).integer = out) :
    let m := machine startupModel (image candidate) choose
    let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨secondCpu candidate, (initial candidate).os⟩
    Core.Steps (Execution.step m) Execution.running
      (.current (initial candidate)) (Execution.follow c (applyOutcome c out)) := by
  have query := queryForces first (valid (initial candidate).os (firstCpu candidate).integer)
  obtain ⟨before, fetch, live, _, _⟩ := toSecond first query
  let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨secondCpu candidate, (initial candidate).os⟩
  have ex : startupModel.executable c.os c.cpu.integer.pc .ordinary := executable (by change (0xd0a74#64 - 0x83000#64).toNat + 4 ≤ 0x5a000; decide)
  have admissible := selected ▸ valid c.os c.cpu.integer
  have edge := Step.syscall (img := image candidate) (perm := startupModel.permissions)
    (canFetch := startupModel.executable) (syscall := Resolved startupModel.admissible choose)
    (c := c) fetch ex live ⟨selected.symm, admissible⟩
  exact before.trans (.step live (.take live edge) (.refl _))

theorem growth_terminal {candidate : Bool} {choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS} {word : Word}
    (first : (firstRequest candidate).map firstRegisters = some firstValues)
    (checked : (growthWalk candidate).map fenceWords = some (0xcffdc, word))
    (valid : Admitted choose)
    (selected : choose (initial candidate).os (secondCpu candidate).integer =
      grantReply (initial candidate).os (requestAddress candidate)) :
    ∃ terminal,
      Core.Run (Execution.step (machine startupModel (image candidate) choose))
        Execution.running (.current (initial candidate)) terminal ∧
      terminal.stop = some .stuck ∧ read64 terminal.config.cpu.integer.mem 0x10c650 = word := by
  have accepted := secondStep first valid selected
  change Core.Steps _ _ _ (Execution.current (afterGrowth candidate)) at accepted
  obtain ⟨s, endReached, facts⟩ := Option.map_eq_some_iff.mp checked
  obtain ⟨later, fetch, live⟩ := walk_sound (choose := choose) 120 endReached
  let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨s, (afterGrowth candidate).os⟩
  refine ⟨.stopped c .stuck, terminal_fence (accepted.trans later) live fetch, rfl, ?_⟩
  exact congrArg Prod.snd facts

theorem mmap_denied {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {s : State} {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (number : s.reg Reg.a7 = 222) (admitted : startupModel.admissible os s out) :
    out = .unsupported 222 := by
  cases admitted with
  | brk call => cases call <;> simp_all
  | brkUnsupported other _ | tidKnown other _ | tidAssigned other _ _ =>
    rw [number] at other
    contradiction
  | exit other => rw [number] at other; rcases other with h | h <;> contradiction
  | unsupported => rw [number]

private theorem appendRun {X : Type} {step : X → X → Prop} {D : X → Prop} {s t u : X}
    (steps : Core.Steps step D s t) (rest : Core.Run step D t u) : Core.Run step D s u := by
  induction steps with
  | refl => exact rest
  | step inside first _ ih => exact .step inside first (ih rest)

theorem refusal_terminal {candidate : Bool} {choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    (first : (firstRequest candidate).map firstRegisters = some firstValues)
    (checked : (refusalWalk candidate).map mmapWords = some (0xd0a8e, 222))
    (valid : Admitted choose)
    (selected : choose (initial candidate).os (secondCpu candidate).integer =
      queryReply (initial candidate).os) :
    ∃ terminal,
      Core.Run (Execution.step (machine startupModel (image candidate) choose))
        Execution.running (.current (initial candidate)) terminal ∧
      terminal.stop = some (.unsupported 222) := by
  have accepted := secondStep first valid selected
  have reply (s : State) (os : NoCompiler.Deployment.Linux.LPSStartup.OS) :
      returnState s ⟨os.vm.currentBrk, [], [], [], []⟩ [] = s.sysRet os.vm.currentBrk := by
    simp only [returnState, Effects.apply, List.foldl_nil, List.append_nil]
    rfl
  simp only [queryReply, applyOutcome, Execution.follow, reply] at accepted
  change Core.Steps _ _ _ (Execution.current (afterRefusal candidate)) at accepted
  obtain ⟨s, endReached, facts⟩ := Option.map_eq_some_iff.mp checked
  obtain ⟨later, fetch, live⟩ := walk_sound (choose := choose) 16 endReached
  let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨s, (afterRefusal candidate).os⟩
  have sPc : s.integer.pc = 0xd0a8e := congrArg Prod.fst facts
  have sNumber : s.integer.reg Reg.a7 = 222 := congrArg Prod.snd facts
  have ex : startupModel.executable c.os c.cpu.integer.pc .ordinary := by
    apply executable
    change (s.integer.pc - 0x83000#64).toNat + 4 ≤ 0x5a000
    rw [sPc]
    decide
  have outcome := mmap_denied sNumber (valid c.os c.cpu.integer)
  have unsupported : startupModel.admissible c.os c.cpu.integer (.unsupported 222) := by
    rw [← outcome]
    exact valid _ _
  have edge := Step.syscall (img := image candidate) (perm := startupModel.permissions)
    (canFetch := startupModel.executable) (syscall := Resolved startupModel.admissible choose)
    (c := c) fetch ex live ⟨outcome.symm, unsupported⟩
  exact ⟨.stopped c (.unsupported 222),
    appendRun (accepted.trans later) (.step live (.take live edge) (.done (fun h => h))), rfl⟩

end Person.Program.Linux.TLSBoot
