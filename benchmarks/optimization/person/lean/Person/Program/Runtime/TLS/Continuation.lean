import Person.Program.Runtime.TLS.Coupling
open NoCompiler.ISA.RV64.Rel

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def tidWalk (candidate : Bool) : Option NoCompiler.ISA.RV64.Mixed.State := do
  let s ← growthWalk candidate
  let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨s, (afterGrowth candidate).os⟩
  walk candidate c.os (.ordinary, 0x73) 12 (fenceSuccessor c).cpu

private theorem hardware_to_io {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {c : Config NoCompiler.Deployment.Linux.LPSStartup.OS} {out : Result NoCompiler.Deployment.Linux.LPSStartup.OS}
    (old : machine startupModel (image candidate) (fun _ _ => .fault) c out) :
    NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick c out := by
  apply SequentialFence.other (step_not_fence old)
  cases old with
  | hardware fetched executable decoded supported step =>
    exact .hardware fetched executable decoded supported step
  | syscall _ _ _ selected =>
    obtain ⟨shape, valid⟩ := selected
    cases shape
    cases valid

private theorem lift_running_path {old new : Config NoCompiler.Deployment.Linux.LPSStartup.OS → Result NoCompiler.Deployment.Linux.LPSStartup.OS → Prop}
    (lift : ∀ ⦃c out⦄, old c out → new c out) {s t : Execution NoCompiler.Deployment.Linux.LPSStartup.OS}
    (path : Core.Steps (Execution.step old) Execution.running s t)
    (there : t.running) :
    Core.Steps (Execution.step new) Execution.running s t := by
  induction path with
  | refl => exact .refl _
  | step live edge rest ih =>
    cases edge with
    | take active old => exact .step live (.take active (lift old)) (ih there)
    | stuck =>
      cases rest with
      | refl => exact there.elim
      | step impossible => exact impossible.elim

theorem hardware_path_to_io {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s t : Execution NoCompiler.Deployment.Linux.LPSStartup.OS}
    (path : Core.Steps
      (Execution.step (machine startupModel (image candidate) (fun _ _ => .fault)))
      Execution.running s t) (there : t.running) :
    Core.Steps (Execution.step (NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick))
      Execution.running s t :=
  lift_running_path (fun {_ _} h => hardware_to_io h) path there

/-- Replay the actual instructions from the successful brk response,
across FENCE and through to the set_tid_address syscall. -/
theorem run_to_tid {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s : NoCompiler.ISA.RV64.Mixed.State} (found : tidWalk candidate = some s) :
    let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨s, (afterGrowth candidate).os⟩
    Core.Steps (Execution.step (NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick))
      Execution.running (.current (afterGrowth candidate)) (.current c) ∧
    (image candidate).fetch s.integer.pc = some (.ordinary, 0x73) ∧
    s.integer.exit = none := by
  obtain ⟨u, fenceFound, pc, _⟩ := tls_link_at_fence candidate
  have fenceWalk : walk candidate (afterGrowth candidate).os (.ordinary, 0x0ff0000f)
      120 (afterGrowth candidate).cpu = some u := fenceFound
  obtain ⟨before, fenceFetch, fenceLive⟩ :=
    walk_sound (choose := fun _ _ => .fault) 120 fenceWalk
  rw [tidWalk, fenceFound] at found
  let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨u, (afterGrowth candidate).os⟩
  have fence : Next (NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick) c (fenceSuccessor c) := by
    apply SequentialFence.fence ⟨_, fenceFetch, rfl⟩ _ fenceLive
    change (initial candidate).os.vm.canFetch u.integer.pc .ordinary
    apply executable
    rw [pc]
    decide
  obtain ⟨after, tidFetch, tidLive⟩ := walk_sound (choose := fun _ _ => .fault) 12 found
  refine ⟨(hardware_path_to_io before fenceLive).trans (.step fenceLive (.take fenceLive fence) ?_),
    tidFetch, tidLive⟩
  exact hardware_path_to_io after tidLive

private def tidRegisters (s : NoCompiler.ISA.RV64.Mixed.State) : Word × Word × Word :=
  (s.integer.pc, s.integer.reg Reg.a7, s.integer.reg Reg.a0)

set_option maxHeartbeats 4000000 in
theorem tid_profile (candidate : Bool) :
    ∃ s, tidWalk candidate = some s ∧
      s.integer.pc = 0xcffea ∧ s.integer.reg Reg.a7 = 96 ∧
      s.integer.reg Reg.a0 = breakBase candidate + 0xd0 := by
  have check : (tidWalk candidate).map tidRegisters =
      some (0xcffea, 96, breakBase candidate + 0xd0) := by
    cases candidate <;> decide +kernel
  obtain ⟨s, found, values⟩ := Option.map_eq_some_iff.mp check
  exact ⟨s, found, congrArg Prod.fst values, congrArg (·.2.1) values, congrArg (·.2.2) values⟩

private abbrev Reply :=
  withWrite (fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm)
    (NoCompiler.Deployment.Linux.AnonymousMmap.extend NoCompiler.Deployment.Linux.LPSStartup.Request)

private theorem tid_reply_iff {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {s : State} {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (number : s.reg Reg.a7 = 96) :
    Reply os s out ↔ NoCompiler.Deployment.Linux.LPSStartup.Request os s out := by
  have noWrite : s.reg Reg.a7 ≠ sysWrite := by rw [number]; decide
  have noMap : ¬ NoCompiler.Deployment.Linux.AnonymousMmap.Request s := by
    intro req
    exact (by decide : (96 : Word) ≠ 222) (number.symm.trans req.1)
  constructor
  · rintro (write | ⟨_, map | ⟨_, base⟩⟩)
    · cases write <;> exact (noWrite ‹_›).elim
    · cases map <;> exact (noMap ‹_›).elim
    · exact base
  · intro base
    exact .inr ⟨noWrite, .inr ⟨noMap, base⟩⟩

def tidReply (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (tid : Word) : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS :=
  .returned {os with tid := some tid} ⟨tid, [], [], [], []⟩ []

private theorem classify_tid {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {s : State} {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (number : s.reg Reg.a7 = 96) (unknown : os.tid = none) (reply : Reply os s out) :
    ∃ tid, 0 < tid.toNat ∧ tid.toNat < 2 ^ 22 ∧ out = tidReply os tid := by
  have base := (tid_reply_iff number).mp reply
  cases base with
  | brk call =>
    cases call <;> simp_all
  | brkUnsupported other _ => simp_all
  | tidKnown _ known => rw [unknown] at known; contradiction
  | tidAssigned _ _ range => exact ⟨_, range.1, range.2, rfl⟩
  | exit num => simp_all
  | unsupported other => exact (other.2.1 number).elim

private theorem boot_tid_unassigned (candidate : Bool) :
    (afterGrowth candidate).os.tid = none := by
  cases candidate <;> rfl

/-- Both directions use the same assigned TID. The user pointers may
differ by the heap displacement, and the selected reply writes no bytes. -/
theorem tid_response_coupling (candidate : Bool) {s : NoCompiler.ISA.RV64.Mixed.State}
    {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS} (reached : tidWalk candidate = some s)
    (reply : Reply (afterGrowth candidate).os s.integer out) :
    ∃ t tid, tidWalk (!candidate) = some t ∧ out = tidReply (afterGrowth candidate).os tid ∧
      Reply (afterGrowth (!candidate)).os t.integer (tidReply (afterGrowth (!candidate)).os tid) := by
  obtain ⟨u, found, _, num, _⟩ := tid_profile candidate
  have same := Option.some.inj (reached.symm.trans found)
  subst u
  obtain ⟨tid, pos, bound, shape⟩ :=
    classify_tid num (boot_tid_unassigned candidate) reply
  obtain ⟨t, found', _, num', _⟩ := tid_profile (!candidate)
  exact ⟨t, tid, found', shape, (tid_reply_iff num').mpr
    (.tidAssigned num' (boot_tid_unassigned _) ⟨pos, bound⟩)⟩

private def brkOnly (pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS) : Selector NoCompiler.Deployment.Linux.LPSStartup.OS :=
  fun os s => if s.reg Reg.a7 = 214 then pick os s else .fault

private theorem brk_to_io {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {c : Config NoCompiler.Deployment.Linux.LPSStartup.OS} {out : Result NoCompiler.Deployment.Linux.LPSStartup.OS}
    (old : machine startupModel (image candidate) (brkOnly pick) c out) :
    NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick c out := by
  apply SequentialFence.other (step_not_fence old)
  cases old with
  | hardware fetched executable decoded supported step =>
    exact .hardware fetched executable decoded supported step
  | syscall fetched executable live selected =>
    obtain ⟨shape, valid⟩ := selected
    by_cases number : c.cpu.integer.reg Reg.a7 = 214
    · simp only [brkOnly, ite_eq_left number] at shape
      refine .syscall fetched executable live ⟨shape, .inr ⟨?_, .inr ⟨?_, valid⟩⟩⟩
      · rw [number]; decide
      · intro req
        exact (by decide : (214 : Word) ≠ 222) (number.symm.trans req.1)
    · have fault : _ = Outcome.fault := shape.trans (ite_eq_right number)
      cases fault
      cases valid

private theorem entry_through_brk {candidate grow : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    (valid : IOAdmitted pick)
    (selected : pick (initial candidate).os (secondCpu candidate).integer =
      secondResponse candidate grow) :
    let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨secondCpu candidate, (initial candidate).os⟩
    Core.Steps (Execution.step (NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick))
      Execution.running (.current (initial candidate))
      (Execution.follow c (applyOutcome c (secondResponse candidate grow))) := by
  have first := firstChecked candidate
  have query := (first_response_coupling candidate
    (valid (initial candidate).os (firstCpu candidate).integer)).1
  have num : (firstCpu candidate).integer.reg Reg.a7 = 214 :=
    congrArg (·.2.1) (firstPrefix (choose := pick) first).2.2.2
  have chosen : brkOnly pick (initial candidate).os (firstCpu candidate).integer =
      queryReply (initial candidate).os := by
    simpa only [brkOnly, ite_eq_left num] using query
  obtain ⟨before, fetched, live, _⟩ := toSecond first chosen
  let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨secondCpu candidate, (initial candidate).os⟩
  have permit : c.os.vm.canFetch c.cpu.integer.pc .ordinary :=
    executable (by change (0xd0a74#64 - 0x83000#64).toNat + 4 ≤ 0x5a000; decide)
  have base := Step.syscall (img := image candidate) (perm := fun os => os.vm.perm)
    (canFetch := fun os => os.vm.canFetch) (syscall := Resolved Reply pick)
    (c := c) fetched permit live ⟨selected.symm, selected ▸ valid _ _⟩
  exact (lift_running_path (fun {_ _} h => brk_to_io h) before live).trans
    (.step live (.take live (.other (step_not_fence base) base)) (.refl _))

theorem entry_to_growth {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer =
      secondResponse candidate true) :
    Core.Steps (Execution.step (NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick))
      Execution.running (.current (initial candidate)) (.current (afterGrowth candidate)) :=
  entry_through_brk valid growth

/-- Follow the refusal branch from the ELF entry to the mmap request in
the very same process machine used by the successful brk branch. -/
theorem boot_to_mmap {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s : NoCompiler.ISA.RV64.Mixed.State} (valid : IOAdmitted pick)
    (refused : pick (initial candidate).os (secondCpu candidate).integer =
      secondResponse candidate false)
    (reached : refusalWalk candidate = some s) :
    Core.Steps (Execution.step (NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick))
      Execution.running (.current (initial candidate))
      (.current ⟨s, (afterRefusal candidate).os⟩) ∧
    (image candidate).fetch s.integer.pc = some (.ordinary, 0x73) ∧
    s.integer.exit = none := by
  have ret (s : State) (os : NoCompiler.Deployment.Linux.LPSStartup.OS) :
      returnState s ⟨os.vm.currentBrk, [], [], [], []⟩ [] = s.sysRet os.vm.currentBrk := by
    simp only [returnState, Effects.apply, List.foldl_nil, List.append_nil]
    rfl
  have entry := entry_through_brk valid refused
  simp only [secondResponse, Bool.false_eq_true, ite_false, queryReply, applyOutcome,
    Execution.follow, ret] at entry
  change Core.Steps _ _ _ (Execution.current (afterRefusal candidate)) at entry
  obtain ⟨after, fetched, live⟩ := walk_sound (choose := fun _ _ => .fault) 16 reached
  exact ⟨entry.trans (hardware_path_to_io after live), fetched, live⟩

/-- A selected TID response is an actual process step. Pairing the
responses preserves the common TID while leaving each TLS allocation intact. -/
theorem tid_return_step {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s : NoCompiler.ISA.RV64.Mixed.State} {tid : Word} (reached : tidWalk candidate = some s)
    (range : 0 < tid.toNat ∧ tid.toNat < 2 ^ 22)
    (selected : pick (afterGrowth candidate).os s.integer =
      tidReply (afterGrowth candidate).os tid) :
    let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨s, (afterGrowth candidate).os⟩
    let t : Config NoCompiler.Deployment.Linux.LPSStartup.OS :=
      ⟨{s with integer := s.integer.sysRet tid}, {(afterGrowth candidate).os with tid := some tid}⟩
    Next (NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick) c t := by
  obtain ⟨_, fetched, live⟩ := run_to_tid (pick := pick) reached
  obtain ⟨u, found, pc, number, _⟩ := tid_profile candidate
  have same := Option.some.inj (reached.symm.trans found)
  subst u
  let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨s, (afterGrowth candidate).os⟩
  have permit : c.os.vm.canFetch c.cpu.integer.pc .ordinary := by
    change (initial candidate).os.vm.canFetch s.integer.pc .ordinary
    apply executable
    rw [pc]
    decide
  have valid := (tid_reply_iff number).mpr
    (NoCompiler.Deployment.Linux.LPSStartup.Request.tidAssigned number (boot_tid_unassigned candidate) range)
  have edge := Step.syscall (img := image candidate) (perm := fun os => os.vm.perm)
    (canFetch := fun os => os.vm.canFetch) (syscall := Resolved Reply pick)
    (c := c) fetched permit live ⟨selected.symm, valid⟩
  have ret : returnState s.integer ⟨tid, [], [], [], []⟩ [] = s.integer.sysRet tid := by
    cases s with
    | mk integer fp fcsr resv =>
      cases integer
      simp [returnState, Effects.apply, State.setMem, State.sysRet, State.setPc, State.setReg, show Reg.a0 ≠ 0 by decide]
  have wrapped := SequentialFence.other (fetch := fun os => os.vm.canFetch) (step_not_fence edge) edge
  change NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick c
    (.next ⟨{s with integer := returnState s.integer ⟨tid, [], [], [], []⟩ []},
      {(afterGrowth candidate).os with tid := some tid}⟩) at wrapped
  rw [ret] at wrapped
  exact wrapped

theorem boot_through_tid {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s : NoCompiler.ISA.RV64.Mixed.State} {tid : Word} (valid : IOAdmitted pick)
    (growth : pick (initial candidate).os (secondCpu candidate).integer =
      secondResponse candidate true)
    (reached : tidWalk candidate = some s)
    (range : 0 < tid.toNat ∧ tid.toNat < 2 ^ 22)
    (selected : pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os tid) :
    let finish : Config NoCompiler.Deployment.Linux.LPSStartup.OS :=
      ⟨{s with integer := s.integer.sysRet tid}, {(afterGrowth candidate).os with tid := some tid}⟩
    Core.Steps (Execution.step (NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick))
      Execution.running (.current (initial candidate)) (.current finish) := by
  obtain ⟨body, _, live⟩ := run_to_tid (pick := pick) reached
  exact (entry_to_growth valid growth).trans
    (body.trans (.step live (.take live (tid_return_step reached range selected)) (.refl _)))

/-- Extend an admitted resolver with a selected reply at one exact
kernel request, retaining admission at every other request. -/
private noncomputable def overrideReply (fallback : Selector NoCompiler.Deployment.Linux.LPSStartup.OS)
    (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (s : State) (out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS) : Selector NoCompiler.Deployment.Linux.LPSStartup.OS :=
  fun other current => by
    classical
    exact if other = os ∧ current = s then out else fallback other current

private theorem override_admitted {fallback : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {s : State} {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (valid : IOAdmitted fallback) (allowed : Reply os s out) :
    IOAdmitted (overrideReply fallback os s out) := by
  intro other current
  unfold overrideReply
  split
  · rename_i same
    simpa only [same.1, same.2] using allowed
  · exact valid _ _

/-- An admitted growth selector on either image has an admitted growth
selector on the other image with an identical TID. The second brk and
TID requests are distinct, so installing one reply preserves the other. -/
theorem match_growth_selector (candidate : Bool) {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    (valid : IOAdmitted pick) {s : NoCompiler.ISA.RV64.Mixed.State} (found : tidWalk candidate = some s) :
    ∃ other : Selector NoCompiler.Deployment.Linux.LPSStartup.OS, ∃ t tid,
      IOAdmitted other ∧ tidWalk (!candidate) = some t ∧
      other (initial (!candidate)).os (secondCpu (!candidate)).integer =
        secondResponse (!candidate) true ∧
      pick (afterGrowth candidate).os s.integer = tidReply (afterGrowth candidate).os tid ∧
      other (afterGrowth (!candidate)).os t.integer = tidReply (afterGrowth (!candidate)).os tid := by
  obtain ⟨t, tid, found', leftChoice, rightAllowed⟩ :=
    tid_response_coupling candidate found (valid _ _)
  let r := !candidate
  let brkPick := overrideReply pick (initial r).os (secondCpu r).integer (secondResponse r true)
  have brkNumber := (second_shape (firstChecked r)).1
  have noWrite : (secondCpu r).integer.reg Reg.a7 ≠ sysWrite := by rw [brkNumber]; decide
  have noMap : ¬ NoCompiler.Deployment.Linux.AnonymousMmap.Request (secondCpu r).integer := by
    intro req
    exact (by decide : (214 : Word) ≠ 222) (brkNumber.symm.trans req.1)
  have brkValid : IOAdmitted brkPick :=
    override_admitted valid (.inr ⟨noWrite, .inr ⟨noMap, secondResponse_admitted r true⟩⟩)
  let other := overrideReply brkPick (afterGrowth r).os t.integer (tidReply (afterGrowth r).os tid)
  have tidNumber : t.integer.reg Reg.a7 = 96 := by
    obtain ⟨u, walk, _, num, _⟩ := tid_profile r
    exact Option.some.inj (walk.symm.trans found') ▸ num
  have distinct : (secondCpu r).integer ≠ t.integer := by
    intro same
    exact (by decide : (214 : Word) ≠ 96) (brkNumber.symm.trans
      ((congrArg (fun s : State => s.reg Reg.a7) same).trans tidNumber))
  refine ⟨other, t, tid, override_admitted brkValid rightAllowed, found', ?_, leftChoice, ?_⟩
  · change other (initial r).os (secondCpu r).integer = secondResponse r true
    simp [other, brkPick, overrideReply, distinct]
  · change other (afterGrowth r).os t.integer = tidReply (afterGrowth r).os tid
    simp [other, overrideReply]

#print axioms entry_to_growth
#print axioms boot_to_mmap
#print axioms run_to_tid
#print axioms tid_profile
#print axioms tid_response_coupling
#print axioms tid_return_step
#print axioms boot_through_tid
#print axioms match_growth_selector

end Person.Program.Linux.TLSBoot
