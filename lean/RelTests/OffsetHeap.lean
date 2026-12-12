import NoCompiler.Deployment.L2
import NoCompiler.Deployment.MixedBinding
import NoCompiler.Deployment.Linux.AnonymousMmap
import NoCompiler.Deployment.Linux.External
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux.OffsetHeap
open NoCompiler.Rel
open Deployment
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def leftBytes : ByteArray := elf_file "fixtures/offset-heap/left.rv64"
private def rightBytes : ByteArray := elf_file "fixtures/offset-heap/right.rv64"
private def bytes (right : Bool) := if right then rightBytes else leftBytes
private def parsed (right : Bool) := parseElf 243 (bytes right)
private def elf (right : Bool) : Elf :=
  ⟨bytes right, linux4K, 243, 0x11158, 0x10040, 5,
    [⟨0x10000, 0, 0x158, 0x158, 4⟩, ⟨0x11158, 0x158, 0x64, 0x64, 5⟩,
     ⟨0x13000, 0, 0, if right then 8193 else 1, 6⟩]⟩

private def textImage : NoCompiler.ISA.RV64.Mixed.Image :=
  ⟨0x11158, #[19, 5, 0, 0, 147, 8, 96, 13, 115, 0, 0, 0, 19, 4, 5, 0, 19, 5, 4, 1, 115, 0, 0, 0, 147, 2, 4, 1, 99, 30, 85, 2, 147, 2, 16, 4, 35, 0, 84, 0, 15, 0, 240, 15, 3, 67, 4, 0, 99, 148, 98, 2, 19, 5, 16, 0, 147, 5, 4, 0, 19, 6, 16, 0, 147, 8, 0, 4, 115, 0, 0, 0, 147, 2, 16, 0, 99, 22, 85, 0, 19, 5, 0, 0, 111, 0, 128, 0, 19, 5, 16, 0, 147, 8, 208, 5, 115, 0, 0, 0]⟩

theorem files_bound (right : Bool) :
    parsed right = some (elf right) ∧ mixedCodeCheck (elf right) textImage = true := by
  cases right <;> exact ⟨rfl, rfl⟩

private def heapBase (right : Bool) : Word :=
  BitVec.ofNat 64 (((elf right).segments.map fun seg => seg.pageEnd linux4K).foldl max 0)

theorem heap_bases : heapBase false = 0x14000 ∧ heapBase true = 0x16000 := ⟨rfl, rfl⟩

private def segmentPages (seg : Segment) : Region :=
  ⟨BitVec.ofNat 64 (seg.pageStart linux4K), seg.pageEnd linux4K - seg.pageStart linux4K⟩

private def os (right : Bool) : NoCompiler.Deployment.Linux.LPSStartup.OS :=
  let segments := (elf right).segments
  ⟨⟨heapBase right, heapBase right, 0x1000000, 65536,
      segments.map segmentPages, [],
      ⟨(segments.filter Segment.readable).map segmentPages,
        (segments.filter Segment.writable).map segmentPages⟩,
      (segments.filter Segment.executable).map segmentPages, []⟩, none, none⟩

private def boot (right : Bool) : Config NoCompiler.Deployment.Linux.LPSStartup.OS :=
  ⟨⟨⟨fun r => if r = Reg.sp then 0x1000000 else 0, (elf right).entry,
      fun a => ((elf right).byte a).getD 0, [], none⟩, fun _ => 0, 0, none⟩, os right⟩

private def pick (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (s : State) : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS :=
  if s.reg 17 = 214 then
    if s.reg 10 = 0 then .returned os ⟨os.vm.currentBrk, [], [], [], []⟩ []
    else .returned {os with vm := NoCompiler.Deployment.Linux.Brk.grant os.vm (s.reg 10)}
      ⟨s.reg 10, [], NoCompiler.Deployment.Linux.Brk.growPages os.vm.currentBrk (s.reg 10), [], []⟩ []
  else if s.reg 17 = sysWrite then
    .returned os ⟨1, [], [], [], []⟩
      [.write (s.reg 10 &&& 0xffffffff#64) (readBytes s.mem (s.reg 11) 1)]
  else .exited {os with halted := some (s.reg 10 &&& 255#64)} (s.reg 10 &&& 255#64) []

private abbrev model := NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine textImage pick

private theorem heap_can_grow (right : Bool) :
    NoCompiler.Deployment.Linux.Brk.CanGrow (os right).vm (heapBase right + 16) := by
  cases right <;>
    (unfold NoCompiler.Deployment.Linux.Brk.CanGrow
     constructor
     · decide
     · intro _
       constructor
       · decide
       · intro r h
         rw [show (os _).vm.liveGrants = [] from rfl, List.append_nil] at h
         simp only [os, elf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil] at h
         rcases h with h | h | h | h
         all_goals first | contradiction | subst r; decide)

private theorem align_byte (a : Word) : aligned a 1 := Nat.mod_one _

private theorem byteAccess {rs : List Region} {a : Word}
    (ok : rs.any (fun r => decide ((a - r.base).toNat < r.size)) = true) :
    ∀ i < 1, ∃ r ∈ rs, r.mem (a + BitVec.ofNat 64 i) := by
  intro i h
  have : i = 0 := by omega
  subst i
  obtain ⟨r, hr, covers⟩ := List.any_eq_true.mp ok
  exact ⟨r, hr, by simpa only [BitVec.add_zero, Machine.Region.mem] using of_decide_eq_true covers⟩

private theorem fetchAllowed {vm : NoCompiler.Deployment.Linux.Brk.VM} {pc : Word} {w : NoCompiler.ISA.RV64.Mixed.Width}
    (ok : vm.execRegions.any (fun r => decide ((pc - r.base).toNat + w.bytes.toNat ≤ r.size)) = true) :
    vm.canFetch pc w := by
  obtain ⟨r, hr, covers⟩ := List.any_eq_true.mp ok
  exact ⟨r, hr, (of_decide_eq_true covers : (pc - r.base).toNat + w.bytes.toNat ≤ r.size)⟩

private theorem noFence {img : NoCompiler.ISA.RV64.Mixed.Image} {pc : Word} {raw : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32}
    (fetch : img.fetch pc = some raw)
    (different : raw.2 &&& 0xf000707f#32 ≠ 0xf#32) : ¬ isFence img pc := by
  rintro ⟨word, h, mask⟩
  have w := congrArg Prod.snd (Option.some.inj (fetch.symm.trans h))
  exact different (w.symm ▸ mask)

private theorem hardwareComputed {c : Config NoCompiler.Deployment.Linux.LPSStartup.OS} {raw op}
    (fetch : textImage.fetch c.cpu.integer.pc = some raw)
    (executable : c.os.vm.canFetch c.cpu.integer.pc raw.1)
    (decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op)
    (supported : ∀ encoding, op ≠ .unmodeled encoding)
    (live : c.cpu.integer.exit = none)
    (allowed : NoCompiler.ISA.RV64.Mixed.Allowed c.os.vm.perm op c.cpu)
    (effect : (NoCompiler.ISA.RV64.Mixed.exec raw.1 op c.cpu).isSome = true) :
    Step textImage (fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm) (fun os => os.vm.canFetch)
      (Resolved (withWrite (fun os => os.vm.perm)
        (NoCompiler.Deployment.Linux.AnonymousMmap.extend NoCompiler.Deployment.Linux.LPSStartup.Request)) pick)
      c (.next ⟨(NoCompiler.ISA.RV64.Mixed.exec raw.1 op c.cpu).getD c.cpu, c.os⟩) :=
  .hardware fetch executable decoded supported
    (.exec fetch decoded live allowed (Deployment.Image.eq_some_getD effect))

local macro "heap_hw" word:term : tactic => `(tactic|
  (apply Core.Run.step
   · change _ = none
     rfl
   · apply Execution.step.take
     · rfl
     · apply SequentialFence.other
       · exact noFence (raw := (.ordinary, $word)) (by rfl) (by decide)
       · refine hardwareComputed (raw := (.ordinary, $word)) (by rfl) (fetchAllowed (by rfl)) rfl ?_ (by rfl) ?_ ?_
         · intro _ impossible
           cases impossible
         · first | exact True.intro | exact byteAccess rfl
         · first
           | decide
           | simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, Prod.fst,
               LdOp.width, StOp.width, align_byte, ite_eq_left, Option.map_some, Option.isSome_some]
   simp (disch := decide) only [Execution.follow, NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec,
     Option.map_some, Option.getD_some, Prod.fst, align_byte, ite_eq_left, ite_eq_right]))

local macro "heap_sys" proof:tacticSeq : tactic => `(tactic|
  (apply Core.Run.step
   · change _ = none
     rfl
   · apply Execution.step.take
     · rfl
     · apply SequentialFence.other
       · exact noFence (raw := (.ordinary, 0x73)) (by rfl) (by decide)
       · refine Step.syscall (out := pick _ _) rfl (fetchAllowed rfl) rfl ⟨rfl, ?_⟩
         · $proof
   dsimp [Execution.follow, applyOutcome, pick]))

local macro "heap_fence" : tactic => `(tactic|
  (apply Core.Run.step
   · change _ = none
     rfl
   · apply Execution.step.take
     · rfl
     · exact .fence ⟨_, rfl, rfl⟩ (fetchAllowed rfl) rfl))

open Lean Elab Tactic in
local elab "close_heap_run" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let args := target.getAppArgs
  unless target.getAppFn.isConstOf ``Core.Run && args.size == 5 && args[4]!.isMVar do
    throwError "expected a run with an unknown endpoint"
  args[4]!.mvarId!.assign args[3]!
  evalTactic (← `(tactic| apply Core.Run.done))

private theorem run_heap (right : Bool) :
    ∃ t, Core.Run (Execution.step model) Execution.running (.current (boot right)) t ∧
      t.stop = some (.exit 0) ∧ t.trace = [.write 1 [65], .exit 0] := by
  cases right <;>
    (refine Exists.intro ?_ ?_
     rotate_left 1
     constructor

     heap_hw 0x00000513
     heap_hw 0x0d600893
     heap_sys
       exact .inr ⟨by decide, .inr ⟨by unfold NoCompiler.Deployment.Linux.AnonymousMmap.Request; decide, .brk (.query rfl (.inl rfl))⟩⟩
     heap_hw 0x00050413
     heap_hw 0x01040513
     heap_sys
       refine .inr ⟨by decide, .inr ⟨by unfold NoCompiler.Deployment.Linux.AnonymousMmap.Request; decide, .brk (.grow rfl
         (by decide) (by decide) (by decide) (by decide) (by first | exact heap_can_grow false | exact heap_can_grow true))⟩⟩
     heap_hw 0x01040293
     heap_hw 0x02551e63
     heap_hw 0x04100293
     heap_hw 0x00540023
     heap_fence
     heap_hw 0x00044303
     heap_hw 0x02629463
     heap_hw 0x00100513
     heap_hw 0x00040593
     heap_hw 0x00100613
     heap_hw 0x04000893
     heap_sys
       exact .inl (.ok 1 rfl (by decide) (by decide) (by decide) (.inr (byteAccess rfl)))
     heap_hw 0x00100293
     heap_hw 0x00551663
     heap_hw 0x00000513
     heap_hw 0x0080006f
     heap_hw 0x05d00893
     heap_sys
       exact .inr ⟨by decide, .inr ⟨by unfold NoCompiler.Deployment.Linux.AnonymousMmap.Request; decide, .exit (.inl rfl)⟩⟩
     close_heap_run
     · intro live
       change some (0 : Word) = none at live
       contradiction
     all_goals constructor <;> rfl)

theorem exact_elf_external_equivalence :
    Core.ObservableEquiv (Execution.step model) (Execution.step model)
      Execution.running Execution.trace Execution.external (.current (boot false)) (.current (boot true)) := by
  obtain ⟨l, left, statusL, traceL⟩ := run_heap false
  obtain ⟨r, right, statusR, traceR⟩ := run_heap true
  exact externalEquiv_of_runs NoCompiler.Deployment.Linux.AnonymousMmap.io_deterministic NoCompiler.Deployment.Linux.AnonymousMmap.io_deterministic
    (fun _ _ => NoCompiler.Deployment.Linux.AnonymousMmap.io_trace_mono) (fun _ _ => NoCompiler.Deployment.Linux.AnonymousMmap.io_trace_mono)
    left right ⟨statusL.trans statusR.symm, traceL.trans traceR.symm⟩

theorem coverage_and_fault_freedom (right : Bool) :
    Covered model (boot right) ∧ FaultFree model (boot right) := by
  obtain ⟨_, run, status, _⟩ := run_heap right
  exact coverage_and_faultFree_of_exit NoCompiler.Deployment.Linux.AnonymousMmap.io_deterministic run status
    (fun _ _ => NoCompiler.Deployment.Linux.AnonymousMmap.io_active)

#print axioms files_bound
#print axioms exact_elf_external_equivalence
#print axioms coverage_and_fault_freedom
end NoCompiler.Deployment.Linux.OffsetHeap
