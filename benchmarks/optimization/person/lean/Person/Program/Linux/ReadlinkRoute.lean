import Person.Program.Linux.ReadlinkEntry
import NoCompiler.Deployment.Linux.Readlink

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
set_option maxRecDepth 10000

private theorem hardware_to_limit {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {c d : Config NoCompiler.Deployment.Linux.LPSStartup.OS} (head : Option Word)
    (edge : Next (NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) (fun _ _ => .fault)) c d) :
    Next (limitMachine bootStackLimit (image candidate) (NoCompiler.Deployment.Linux.RobustList.resolver pick))
      (NoCompiler.Deployment.Linux.RobustList.attach head c) (NoCompiler.Deployment.Linux.RobustList.attach head d) := by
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

theorem boot_to_readlink {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s u v w : NoCompiler.ISA.RV64.Mixed.State} (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer =
      secondResponse candidate true)
    (tid : tidWalk candidate = some s)
    (selected : pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os 1)
    (robust : robustWalk candidate 1 = some u) (limit : limitWalk candidate = some v)
    (readlink : readlinkWalk candidate = some w) :
    let os := {(afterGrowth candidate).os with tid := some 1}
    let c := NoCompiler.Deployment.Linux.RobustList.attach (some (breakBase candidate + 0xe0)) (⟨w, os⟩ : Config NoCompiler.Deployment.Linux.LPSStartup.OS)
    Core.Steps (Execution.step (limitMachine bootStackLimit (image candidate) (NoCompiler.Deployment.Linux.RobustList.resolver pick)))
      Execution.running (.current (NoCompiler.Deployment.Linux.RobustList.attach none (initial candidate))) (.current c) ∧
    (image candidate).fetch w.integer.pc = some (.ordinary, 0x73) ∧ w.integer.exit = none := by
  have before := boot_through_limit bootStackLimit valid growth tid selected robust limit
  simp only [applyOutcome, Execution.follow] at before
  rw [readlinkWalk, limit] at readlink
  obtain ⟨body, fetched, live⟩ := walk_sound (choose := fun _ _ => .fault) 1000 readlink
  have io := hardware_path_to_io (pick := fun _ _ => .fault) body live
  exact ⟨before.trans (NoCompiler.Deployment.Linux.RobustList.lift_prefix (fun _ _ edge => hardware_to_limit _ edge) io),
    fetched, live⟩

/-- At either exact callsite, every admitted filesystem response has
a peer response with the same bytes or error and a writable destination. -/
theorem readlink_response_coupling (candidate : Bool)
    (lookup : Word → List Byte → NoCompiler.Deployment.Linux.Readlink.Lookup)
    {s : NoCompiler.ISA.RV64.Mixed.State} {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (reached : readlinkWalk candidate = some s)
    (selected : NoCompiler.Deployment.Linux.Readlink.Call (fun os => os.vm.perm) (fun _ => lookup)
      (afterGrowth candidate).os s.integer out) :
    ∃ t out', readlinkWalk (!candidate) = some t ∧
      NoCompiler.Deployment.Linux.Readlink.Call (fun os => os.vm.perm) (fun _ => lookup)
        (afterGrowth (!candidate)).os t.integer out' ∧ NoCompiler.Deployment.Linux.Readlink.Matched out out' := by
  obtain ⟨u, found, args, pathL, _⟩ := readlink_profile candidate
  have eq := Option.some.inj (reached.symm.trans found)
  subst u
  obtain ⟨t, found', args', pathR, writeR⟩ := readlink_profile (!candidate)
  have capacityL : s.integer.reg 13 = 4096 := congrArg (·.2.2.2.1) args
  have capacityR : t.integer.reg 13 = 4096 := congrArg (·.2.2.2.1) args'
  have fdL : s.integer.reg 10 = -(100 : Word) := congrArg (·.2.2.1) args
  have fdR : t.integer.reg 10 = -(100 : Word) := congrArg (·.2.2.1) args'
  have number : t.integer.reg 17 = 78 := congrArg (·.2.1) args'
  obtain ⟨out', other, paired⟩ := NoCompiler.Deployment.Linux.Readlink.match_call selected pathL pathR
    (congrArg (fun fd => lookup fd selfExeName) (fdL.trans fdR.symm))
    (capacityL.trans capacityR.symm) number (fun target _ i inside => by
      apply writeR i
      have bound := List.length_take_le (i := (t.integer.reg 13).toNat) (l := target)
      have cap : (t.integer.reg 13).toNat = 4096 := congrArg BitVec.toNat capacityR
      exact Nat.lt_of_lt_of_le inside (Nat.le_trans bound (Nat.le_of_eq cap)))
  exact ⟨t, out', found', other, paired⟩

#print axioms readlink_response_coupling

#print axioms boot_to_readlink

end Person.Program.Linux.TLSBoot
