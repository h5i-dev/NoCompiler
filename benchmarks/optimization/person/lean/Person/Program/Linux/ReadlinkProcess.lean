import Person.Program.Linux.ReadlinkRoute

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
set_option maxRecDepth 10000

private abbrev OS := NoCompiler.Deployment.Linux.RobustList.Registered NoCompiler.Deployment.Linux.LPSStartup.OS
private def permissions (os : OS) : Perm := os.base.vm.perm

private abbrev startupRequest :=
  NoCompiler.Deployment.Linux.StackLimit.request (fun _ : OS => bootStackLimit) permissions robustRequest

/-- The concrete startup resolver reads the deployment's lookup for
/proc/self/exe. Its response is admitted only after the pathname and
buffer access are checked by the relation. -/
noncomputable def readlinkResolver (lookup : Word → List Byte → NoCompiler.Deployment.Linux.Readlink.Lookup)
    (pick : Selector OS) (os : OS) (s : State) : Outcome OS :=
  if s.reg 17 = 78 then
    match lookup (s.reg 10) selfExeName with
    | .target target => .returned os (NoCompiler.Deployment.Linux.Readlink.output (s.reg 12) (target.take (s.reg 13).toNat)) []
    | .error errno => .returned os ⟨-(BitVec.ofNat 64 (errno.val + 1)), [], [], [], []⟩ []
  else limitResolver bootStackLimit pick os s

private def requests (lookup : Word → List Byte → NoCompiler.Deployment.Linux.Readlink.Lookup)
    (os : OS) (s : State) (out : Outcome OS) : Prop :=
  NoCompiler.Deployment.Linux.Readlink.Call permissions (fun _ => lookup) os s out ∨
    (s.reg 17 ≠ 78 ∧ startupRequest os s out)

def readlinkMachine (lookup : Word → List Byte → NoCompiler.Deployment.Linux.Readlink.Lookup)
    (img : NoCompiler.ISA.RV64.Mixed.Image) (pick : Selector OS) : Config OS → Result OS → Prop :=
  SequentialFence img (fun os => os.base.vm.canFetch)
    (Step img permissions (fun os => os.base.vm.canFetch)
      (Resolved (requests lookup) (readlinkResolver lookup pick)))

private theorem old_declines {os : OS} {s : State} {out : Outcome OS}
    (number : s.reg 17 = 78) (old : startupRequest os s out) : out = .unsupported 78 := by
  rcases old with call | ⟨_, old⟩
  · cases call with
    | query args _ | copy args _ _ =>
      exact ((by decide : (78 : Word) ≠ 261) (number.symm.trans args.1)).elim
  · have notRobust : s.reg 17 ≠ NoCompiler.Deployment.Linux.RobustList.syscallNumber := by rw [number]; decide
    unfold robustRequest NoCompiler.Deployment.Linux.RobustList.request at old
    rw [ite_eq_right notRobust] at old
    obtain ⟨o, chosen, rfl⟩ := old
    have result : o = .unsupported 78 := by
      rcases chosen with write | ⟨_, map | ⟨_, rest⟩⟩
      · cases write <;> simp_all [sysWrite]
      · cases map with
        | failure map | success map _ =>
          exact ((by decide : (78 : Word) ≠ 222) (number.symm.trans map.1)).elim
      · cases rest with
        | brk call => cases call <;> simp_all
        | brkUnsupported _ _ | tidKnown _ _ | tidAssigned _ _ _ | exit _ => simp_all
        | unsupported => rw [show s.reg Reg.a7 = 78 from number]
    subst o
    rfl

private theorem returning_prefix {lookup : Word → List Byte → NoCompiler.Deployment.Linux.Readlink.Lookup}
    {img : NoCompiler.ISA.RV64.Mixed.Image} {pick : Selector OS} {s t : Execution OS}
    (path : Core.Steps (Execution.step (limitMachine bootStackLimit img pick)) Execution.running s t)
    (atEnd : t.running) :
    Core.Steps (Execution.step (readlinkMachine lookup img pick)) Execution.running s t := by
  induction path with
  | refl => exact .refl _
  | step live edge tail ih =>
    have stopped {c : Config OS} {why : Stop} {finish : Execution OS}
        (rest : Core.Steps (Execution.step (limitMachine bootStackLimit img pick)) Execution.running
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
          by_cases number : c.cpu.integer.reg 17 = 78
          · have terminal := old_declines number allowed.2
            subst out
            exact (stopped tail atEnd).elim
          · refine .step live (.take active (.other ordinary (.syscall fetch exec running ?_))) (ih atEnd)
            exact ⟨by simp only [readlinkResolver, ite_eq_right number]; exact allowed.1,
              .inr ⟨number, allowed.2⟩⟩

/-- Compose the checked ELF startup, path permissions, and the
deployment filesystem answer through the readlinkat return. -/
theorem boot_through_readlink {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s u v w : NoCompiler.ISA.RV64.Mixed.State} (lookup : Word → List Byte → NoCompiler.Deployment.Linux.Readlink.Lookup)
    (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer = secondResponse candidate true)
    (tid : tidWalk candidate = some s)
    (selected : pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os 1)
    (robust : robustWalk candidate 1 = some u) (limit : limitWalk candidate = some v)
    (readlink : readlinkWalk candidate = some w) :
    let os := {(afterGrowth candidate).os with tid := some 1}
    let c := NoCompiler.Deployment.Linux.RobustList.attach (some (breakBase candidate + 0xe0)) (⟨w, os⟩ : Config NoCompiler.Deployment.Linux.LPSStartup.OS)
    let pick' := NoCompiler.Deployment.Linux.RobustList.resolver pick
    Core.Steps (Execution.step (readlinkMachine lookup (image candidate) pick')) Execution.running
      (.current (NoCompiler.Deployment.Linux.RobustList.attach none (initial candidate)))
      (Execution.follow c (applyOutcome c (readlinkResolver lookup pick' c.os w.integer))) := by
  obtain ⟨before, fetched, live⟩ := boot_to_readlink valid growth tid selected robust limit readlink
  obtain ⟨s', found, args, readable, writable⟩ := readlink_profile candidate
  have eq := Option.some.inj (readlink.symm.trans found)
  subst s'
  let c := NoCompiler.Deployment.Linux.RobustList.attach (some (breakBase candidate + 0xe0))
    (⟨w, {(afterGrowth candidate).os with tid := some 1}⟩ : Config NoCompiler.Deployment.Linux.LPSStartup.OS)
  have pc : w.integer.pc = 0xd64f4 := congrArg Prod.fst args
  have number : w.integer.reg 17 = 78 := congrArg (·.2.1) args
  have size : w.integer.reg 13 = 4096 := congrArg (·.2.2.2.1) args
  have positive : 0 < (w.integer.reg 13).toNat := by rw [size]; decide
  have ex : c.os.base.vm.canFetch w.integer.pc .ordinary := by
    change (initial candidate).os.vm.canFetch w.integer.pc .ordinary
    apply executable (candidate := candidate)
    rw [pc]
    decide
  let result := readlinkResolver lookup (NoCompiler.Deployment.Linux.RobustList.resolver pick) c.os w.integer
  have allowed : NoCompiler.Deployment.Linux.Readlink.Call permissions (fun _ => lookup) c.os w.integer result := by
    unfold result
    simp only [readlinkResolver, ite_eq_left number]
    cases answer : lookup (w.integer.reg 10) selfExeName with
    | error errno => exact .failure number positive readable answer
    | target data =>
      refine .copy number positive readable answer ?_
      intro i hi
      apply writable i
      have bound := List.length_take_le (i := (w.integer.reg 13).toNat) (l := data)
      have cap : (w.integer.reg 13).toNat = 4096 := congrArg BitVec.toNat size
      exact Nat.lt_of_lt_of_le hi (Nat.le_trans bound (Nat.le_of_eq cap))
  have edge : readlinkMachine lookup (image candidate) (NoCompiler.Deployment.Linux.RobustList.resolver pick) c
      (applyOutcome c result) := by
    have base := Step.syscall (img := image candidate) (perm := permissions)
      (canFetch := fun os => os.base.vm.canFetch) (c := c) fetched ex live
      (show Resolved (requests lookup) (readlinkResolver lookup (NoCompiler.Deployment.Linux.RobustList.resolver pick)) c.os w.integer result from
        ⟨rfl, Or.inl allowed⟩)
    exact .other (step_not_fence base) base
  exact (returning_prefix before live).trans (.step live (.take live edge) (.refl _))

#print axioms boot_through_readlink

end Person.Program.Linux.TLSBoot
