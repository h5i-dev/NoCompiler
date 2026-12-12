import Person.Program.Runtime.Allocator.AfterBins

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

/-- First allocator lock release after initializing the bin links. -/
def unlockPC : Word := 0xc56dc

noncomputable def unlockWalk (candidate : Bool) : Option NoCompiler.ISA.RV64.Mixed.State := do
  let s ← binsWalk candidate
  allocatorWalkUntil candidate (allocatorOS candidate) (fun pc _ => pc == unlockPC) 8
    (fastCompactBins 127 s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 14000000 in
set_option Elab.async false in
theorem unlock_profile (candidate : Bool) :
    ∃ s, unlockWalk candidate = some s ∧ s.integer.reg 15 = 0xe3aa8 := by
  have checked : (unlockWalk candidate).map (fun s => s.integer.reg 15) = some 0xe3aa8 := by
    cases candidate <;> decide +kernel
  exact Option.map_eq_some_iff.mp checked

/-- The checked release clears the four lock bytes and advances the PC. -/
def released (s : NoCompiler.ISA.RV64.Mixed.State) : NoCompiler.ISA.RV64.Mixed.State :=
  { s with integer :=
      (s.integer.setMem (writeLE s.integer.mem 0xe3aa8 0 4)).setPc (unlockPC + 4) }

set_option maxRecDepth 100000 in
theorem unlock_step (candidate : Bool) (pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS)
    {s : NoCompiler.ISA.RV64.Mixed.State} (pc : s.integer.pc = unlockPC)
    (live : s.integer.exit = none) (lock : s.integer.reg 15 = 0xe3aa8) :
    Execution.step (machine startupModel (image candidate) pick)
      (.current ⟨s, allocatorOS candidate⟩) (.current ⟨released s, allocatorOS candidate⟩) := by
  have fetched : (image candidate).fetch s.integer.pc = some (.ordinary, 0x0807a02f) := by
    rw [pc, exact_fetch]
    cases candidate <;> decide +kernel
  have decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x0807a02f) =
      some (.amo .swap false 0 15 0) := by decide
  have executablePC : (allocatorOS candidate).vm.canFetch s.integer.pc .ordinary := by
    rw [pc]
    exact executable (candidate := candidate) (by decide)
  have writable : (⟨0xe3000, 0x2a000⟩ : Region) ∈ (allocatorOS candidate).vm.perm.wr := by
    cases candidate <;> decide +kernel
  have span : (⟨0xe3000, 0x2a000⟩ : Region).covers (s.integer.reg 15) 4 := by
    rw [lock]
    decide
  have allowed : NoCompiler.ISA.RV64.Mixed.Allowed (allocatorOS candidate).vm.perm (.amo .swap false 0 15 0) s :=
    ⟨Machine.Perm.canRead_of_covers (List.mem_append_right _ writable) span,
      fun _ => Machine.Perm.canWrite_of_covers writable span⟩
  have effect : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.amo .swap false 0 15 0) s = some (released s) := by
    simp [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.amoBytes, NoCompiler.ISA.RV64.Mixed.amoVal, NoCompiler.ISA.RV64.Mixed.Width.bytes,
      released, pc, lock, State.setReg]
    decide
  have hardware : machine startupModel (image candidate) pick
      ⟨s, allocatorOS candidate⟩ (.next ⟨released s, allocatorOS candidate⟩) :=
    .hardware fetched executablePC decoded (by intro _ h; cases h)
      (.exec fetched decoded live allowed effect)
  exact .take live hardware

theorem replay_through_unlock {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {r : NoCompiler.ISA.RV64.Mixed.State} (random : randomWalk candidate = some r) :
    ∃ s, unlockWalk candidate = some s ∧
      let os := allocatorOS candidate
      let post := returnState r.integer (NoCompiler.Deployment.Linux.Readlink.output (r.integer.reg 10) allocatorSeed) []
      Core.Steps (Execution.step (machine startupModel (image candidate) pick)) Execution.running
        (.current ⟨{r with integer := post}, os⟩) (.current ⟨released s, os⟩) := by
  obtain ⟨bins, entered, before⟩ := replay_through_bins (pick := pick) random
  obtain ⟨s, found, lock⟩ := unlock_profile candidate
  have checked := found
  rw [unlockWalk, entered] at checked
  change allocatorWalkUntil candidate (allocatorOS candidate) (fun pc _ => pc == unlockPC)
    8 (fastCompactBins 127 bins) = some s at checked
  rw [fastCompactBins_eq] at checked
  obtain ⟨path, ⟨_, _, stop⟩, live⟩ :=
    allocator_walk_until_sound (pick := pick) 8 checked
  exact ⟨s, found, before.trans (path.trans
    (.step live (unlock_step candidate pick (beq_iff_eq.mp stop) live lock) (.refl _)))⟩

/-- The release is reachable from the Linux handoff after the verified
startup and entropy response in the allocator profile. -/
theorem boot_through_unlock {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s u v w r : NoCompiler.ISA.RV64.Mixed.State} (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer = secondResponse candidate true)
    (tid : tidWalk candidate = some s)
    (selected : pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os 1)
    (robust : robustWalk candidate 1 = some u) (limit : limitWalk candidate = some v)
    (readlink : readlinkWalk candidate = some w) (random : randomWalk candidate = some r) :
    ∃ t, unlockWalk candidate = some t ∧
      Core.Steps (Execution.step (randomMachine true allocatorSeed (image candidate)
        (NoCompiler.Deployment.Linux.RobustList.resolver pick))) Execution.running
        (.current (NoCompiler.Deployment.Linux.RobustList.attach none (initial candidate)))
        (.current (NoCompiler.Deployment.Linux.RobustList.attach (some (breakBase candidate + 0xe0))
          ⟨released t, allocatorOS candidate⟩)) := by
  have before := boot_through_random (ready := true) (bytes := allocatorSeed) (fun _ => rfl)
    valid growth tid selected robust limit readlink random
  simp only [randomResolver, ite_true, applyOutcome, Execution.follow] at before
  obtain ⟨t, found, replay⟩ := replay_through_unlock (pick := fun _ _ => .fault) random
  exact ⟨t, found, before.trans (NoCompiler.Deployment.Linux.RobustList.lift_prefix (fun _ _ edge => hardware_to_random _ edge) replay)⟩

#print axioms boot_through_unlock
#print axioms replay_through_unlock
#print axioms unlock_profile

end Person.Program.Linux.TLSBoot
