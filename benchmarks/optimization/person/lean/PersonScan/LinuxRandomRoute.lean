import PersonScan.LinuxRandomEntry
import NoCompiler.Rel.Replacement.Mixed.LinuxGetRandom

namespace PersonScan.LinuxFinal.TLSBoot
open NoCompiler NoCompiler.Rel LinuxProcess
set_option maxRecDepth 10000

private abbrev OS := RobustList.Registered LPSStartup.OS
def bootLookup (_ : Word) (_ : List Byte) : Readlink.Lookup := .target randomReplayTarget

private theorem hardware_to_readlink {candidate : Bool} {pick : Selector LPSStartup.OS}
    {c d : Config LPSStartup.OS} (head : Option Word)
    (edge : Next (LPSAnonymousMmap.ioMachine (image candidate) (fun _ _ => .fault)) c d) :
    Next (readlinkMachine bootLookup (image candidate) (RobustList.resolver pick))
      (RobustList.attach head c) (RobustList.attach head d) := by
  unfold Next at *
  generalize eq : Result.next d = out at edge
  cases edge with
  | fence inst executable live =>
    cases eq
    exact .fence inst executable live
  | other ordinary edge =>
    refine .other ordinary ?_
    cases edge with
    | hardware fetched executable decoded supported step =>
      cases eq
      exact .hardware fetched executable decoded supported step
    | syscall _ _ _ admissible =>
      have fault := admissible.1
      change _ = Outcome.fault at fault
      cases fault
      cases eq

theorem boot_to_random {candidate : Bool} {pick : Selector LPSStartup.OS}
    {s u v w x : RV64Mixed.State} (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer = secondResponse candidate true)
    (tid : tidWalk candidate = some s)
    (selected : pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os 1)
    (robust : robustWalk candidate 1 = some u) (limit : limitWalk candidate = some v)
    (readlink : readlinkWalk candidate = some w) (random : randomWalk candidate = some x) :
    let os := {(afterGrowth candidate).os with tid := some 1}
    let c := RobustList.attach (some (breakBase candidate + 0xe0)) (⟨x, os⟩ : Config LPSStartup.OS)
    Core.Steps (Execution.step (readlinkMachine bootLookup (image candidate) (RobustList.resolver pick)))
      Execution.running (.current (RobustList.attach none (initial candidate))) (.current c) ∧
    (image candidate).fetch x.integer.pc = some (.ordinary, 0x73) ∧ x.integer.exit = none := by
  have before := boot_through_readlink bootLookup valid growth tid selected robust limit readlink
  obtain ⟨w', found, args, _, _⟩ := readlink_profile candidate
  have eq := Option.some.inj (readlink.symm.trans found)
  subst w'
  have number : w.integer.reg 17 = 78 := congrArg (·.2.1) args
  have capacity : w.integer.reg 13 = 4096 := congrArg (·.2.2.2.1) args
  have take : randomReplayTarget.take (4096 : Word).toNat = randomReplayTarget := by decide
  simp only [readlinkResolver, ite_eq_left number, bootLookup, capacity, take,
    applyOutcome, Execution.follow] at before
  rw [randomWalk, readlink] at random
  obtain ⟨body, fetched, live⟩ := walk_sound (choose := fun _ _ => .fault) 1500 random
  have io := hardware_path_to_io (pick := fun _ _ => .fault) body live
  exact ⟨before.trans (RobustList.lift_prefix (fun _ _ edge => hardware_to_readlink _ edge) io),
    fetched, live⟩

/-- For either ELF, transport any admitted entropy or readiness result
to the corresponding getrandom call on the other ELF. -/
theorem random_response_coupling (candidate initialized : Bool)
    {s : RV64Mixed.State} {out : Outcome LPSStartup.OS}
    (reached : randomWalk candidate = some s)
    (selected : GetRandom.Call initialized (fun os => os.vm.perm)
      (afterGrowth candidate).os s.integer out) :
    ∃ t other, randomWalk (!candidate) = some t ∧
      GetRandom.Call initialized (fun os => os.vm.perm)
        (afterGrowth (!candidate)).os t.integer other ∧ Readlink.Matched out other := by
  obtain ⟨u, found, args, _⟩ := random_profile candidate
  have eq := Option.some.inj (reached.symm.trans found)
  subst u
  obtain ⟨t, found', args', writable⟩ := random_profile (!candidate)
  have sizeL : s.integer.reg 11 = 8 := congrArg (·.2.2.1) args
  have sizeR : t.integer.reg 11 = 8 := congrArg (·.2.2.1) args'
  have request : GetRandom.Request t.integer := by
    refine ⟨congrArg Prod.fst args', congrArg (·.2.2.2.1) args', ?_⟩
    rw [sizeR]
    decide
  have safe : (afterGrowth (!candidate)).os.vm.perm.canWrite
      (t.integer.reg 10) (t.integer.reg 11).toNat := by
    rw [sizeR]
    exact writable
  obtain ⟨other, reply, paired⟩ := GetRandom.match_call selected request (sizeL.trans sizeR.symm) safe
  exact ⟨t, other, found', reply, paired⟩

#print axioms boot_to_random
#print axioms random_response_coupling

end PersonScan.LinuxFinal.TLSBoot
