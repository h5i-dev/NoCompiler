import Person.Program.Runtime.Allocator.Entry
import Person.Program.Runtime.Allocator.Growth

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel LinuxProcess
set_option maxRecDepth 10000

theorem hardware_to_random {candidate : Bool} {pick : Selector LPSStartup.OS}
    {c d : Config LPSStartup.OS} (head : Option Word)
    (step : Next (machine startupModel (image candidate) (fun _ _ => .fault)) c d) :
    Next (randomMachine true allocatorSeed (image candidate) (RobustList.resolver pick))
      (RobustList.attach head c) (RobustList.attach head d) := by
  unfold Next at *
  generalize shape : Result.next d = out at step
  have ordinary := step_not_fence step
  cases step with
  | hardware fetched executable decoded supported hw =>
    cases shape
    exact .other ordinary (.hardware fetched executable decoded supported hw)
  | syscall _ _ _ admitted =>
    have fault := admitted.1
    change _ = Outcome.fault at fault
    cases fault
    cases shape

/-- Compose the full boot certificate with the allocation interval, using
the AMO and LR/SC semantics of the exact binaries. -/
theorem boot_to_allocator_query {candidate : Bool} {pick : Selector LPSStartup.OS}
    {s u v w x q : RV64Mixed.State} (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer = secondResponse candidate true)
    (tid : tidWalk candidate = some s)
    (selected : pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os 1)
    (robust : robustWalk candidate 1 = some u) (limit : limitWalk candidate = some v)
    (readlink : readlinkWalk candidate = some w) (random : randomWalk candidate = some x)
    (query : allocatorQueryWalk candidate = some q) :
    let c := RobustList.attach (some (breakBase candidate + 0xe0))
      (⟨q, allocatorOS candidate⟩ : Config LPSStartup.OS)
    Core.Steps (Execution.step (randomMachine true allocatorSeed (image candidate)
      (RobustList.resolver pick))) Execution.running
      (.current (RobustList.attach none (initial candidate))) (.current c) ∧
    (image candidate).fetch q.integer.pc = some (.ordinary, 0x73) ∧ q.integer.exit = none := by
  have before := boot_through_random (ready := true) (bytes := allocatorSeed) (fun _ => rfl)
    valid growth tid selected robust limit readlink random
  simp only [randomResolver, ite_true, applyOutcome, Execution.follow] at before
  rw [allocatorQueryWalk, random] at query
  obtain ⟨body, fetched, live⟩ := allocator_walk_sound (pick := fun _ _ => .fault) 2500 query
  exact ⟨before.trans (RobustList.lift_prefix (fun _ _ edge => hardware_to_random _ edge) body),
    fetched, live⟩

#print axioms boot_to_allocator_query

end Person.Program.Linux.TLSBoot
