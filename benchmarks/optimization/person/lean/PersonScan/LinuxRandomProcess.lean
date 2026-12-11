import PersonScan.LinuxRandomRoute
import NoCompiler.Rel.Replacement.Mixed.LinuxReturningExtension

namespace PersonScan.LinuxFinal.TLSBoot
open NoCompiler NoCompiler.Rel LinuxProcess
set_option maxRecDepth 10000

private abbrev OS := RobustList.Registered LPSStartup.OS
private def permissions (os : OS) : Perm := os.base.vm.perm

private def prior (os : OS) (s : State) (out : Outcome OS) : Prop :=
  Readlink.Call permissions (fun _ => bootLookup) os s out ∨
  (s.reg 17 ≠ 78 ∧ StackLimit.request (fun _ => bootStackLimit) permissions robustRequest os s out)

private theorem old_declines {os : OS} {s : State} {out : Outcome OS}
    (number : s.reg 17 = 278) (old : prior os s out) : out = .unsupported 278 := by
  rcases old with link | ⟨_, limit | ⟨_, old⟩⟩
  · cases link with
    | copy n _ _ _ _ | failure n _ _ _ =>
      exact ((by decide : (278 : Word) ≠ 78) (number.symm.trans n)).elim
  · cases limit with
    | query args _ | copy args _ _ =>
      exact ((by decide : (278 : Word) ≠ 261) (number.symm.trans args.1)).elim
  · have notRobust : s.reg 17 ≠ RobustList.syscallNumber := by rw [number]; decide
    unfold robustRequest RobustList.request at old
    rw [ite_eq_right notRobust] at old
    obtain ⟨o, chosen, rfl⟩ := old
    have result : o = .unsupported 278 := by
      rcases chosen with write | ⟨_, map | ⟨_, rest⟩⟩
      · cases write <;> simp_all [sysWrite]
      · cases map with
        | failure map | success map _ =>
          exact ((by decide : (278 : Word) ≠ 222) (number.symm.trans map.1)).elim
      · cases rest with
        | brk call => cases call <;> simp_all [Reg.a7]
        | brkUnsupported _ _ | tidKnown _ _ | tidAssigned _ _ _ | exit _ => simp_all
        | unsupported => rw [show s.reg Reg.a7 = 278 from number]
    subst o
    rfl

def randomResolver (ready : Bool) (bytes : List Byte) : Selector OS :=
  fun os s =>
    if ready then .returned os (Readlink.output (s.reg 10) bytes) []
    else .returned os ⟨-(11 : Word), [], [], [], []⟩ []

def randomMachine (ready : Bool) (bytes : List Byte) (img : RV64Mixed.Image)
    (pick : Selector OS) : Config OS → Result OS → Prop :=
  ReturningExtension.machine 278 img permissions (fun os => os.base.vm.canFetch)
    prior (GetRandom.Call ready permissions) (readlinkResolver bootLookup pick) (randomResolver ready bytes)

/-- Execute the verified boot path and its entropy response. Either
readiness result is supported and the initialized response bytes are inputs. -/
theorem boot_through_random {candidate : Bool} {pick : Selector LPSStartup.OS}
    {s u v w x : RV64Mixed.State} {ready : Bool} {bytes : List Byte}
    (length : ready = true → bytes.length = 8) (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer = secondResponse candidate true)
    (tid : tidWalk candidate = some s)
    (selected : pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os 1)
    (robust : robustWalk candidate 1 = some u) (limit : limitWalk candidate = some v)
    (readlink : readlinkWalk candidate = some w) (random : randomWalk candidate = some x) :
    let os := {(afterGrowth candidate).os with tid := some 1}
    let c := RobustList.attach (some (breakBase candidate + 0xe0)) (⟨x, os⟩ : Config LPSStartup.OS)
    Core.Steps (Execution.step (randomMachine ready bytes (image candidate) (RobustList.resolver pick)))
      Execution.running (.current (RobustList.attach none (initial candidate)))
      (Execution.follow c (applyOutcome c (randomResolver ready bytes c.os x.integer))) := by
  obtain ⟨before, fetched, live⟩ := boot_to_random valid growth tid selected robust limit readlink random
  obtain ⟨y, found, args, writable⟩ := random_profile candidate
  have same := Option.some.inj (random.symm.trans found)
  subst y
  let c := RobustList.attach (some (breakBase candidate + 0xe0))
    (⟨x, {(afterGrowth candidate).os with tid := some 1}⟩ : Config LPSStartup.OS)
  have pc : x.integer.pc = 0xc9410 := congrArg (·.2.2.2.2) args
  have number : x.integer.reg 17 = 278 := congrArg Prod.fst args
  have count : x.integer.reg 11 = 8 := congrArg (·.2.2.1) args
  have request : GetRandom.Request x.integer := by
    refine ⟨number, congrArg (·.2.2.2.1) args, ?_⟩
    rw [count]; decide
  have executableHere : c.os.base.vm.canFetch x.integer.pc .ordinary := by
    change (initial candidate).os.vm.canFetch x.integer.pc .ordinary
    apply executable (candidate := candidate)
    rw [pc]
    decide
  have answered : GetRandom.Call ready permissions c.os x.integer
      (randomResolver ready bytes c.os x.integer) := by
    cases ready with
    | false => exact .notReady request rfl
    | true =>
      have len := length rfl
      refine .ready request rfl bytes ?_ ?_
      · rw [count]; exact len
      · rw [len]; exact writable
  have lifted : Core.Steps (Execution.step (randomMachine ready bytes (image candidate)
      (RobustList.resolver pick))) Execution.running
      (.current (RobustList.attach none (initial candidate))) (.current c) :=
    ReturningExtension.lift_path (fun _ _ _ => old_declines) before live
  have edge : randomMachine ready bytes (image candidate) (RobustList.resolver pick) c
      (applyOutcome c (randomResolver ready bytes c.os x.integer)) :=
    ReturningExtension.return_step number fetched executableHere live answered
  exact lifted.trans (.step live (.take live edge) (.refl _))

#print axioms boot_through_random

end PersonScan.LinuxFinal.TLSBoot
