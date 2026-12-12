import Person.Program.Linux.Final
import Person.Program.Dispatch.Process
open NoCompiler.ISA.RV64.Rel

/-! Carry the selected node's verified dispatcher link through the
actual outgoing convolution call. The tensor and helper premises are
the local coverage obligations of ConvEvalPrefix. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
open Person.Program.Caller.Provenance
open Person.Program.Dispatch.Process

theorem hot_call_from_registered_node {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → Outcome OS → Prop}
    {node conv saved setup hot : Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : node.cpu.integer.pc = SelectedNode.entry) (live : node.cpu.integer.exit = none)
    (link : aligned (node.cpu.integer.reg 1) 4)
    (absent : read64 node.cpu.integer.mem (node.cpu.integer.reg 8 + 64) = 0)
    (registered : RegisteredNode node.cpu.integer.mem (node.cpu.integer.reg 20))
    (dispatch : Core.Run (Next (Step img perm exec syscall))
      (fun c => inDom SelectedNode.domain c.cpu.integer ∨ DispatchPC c.cpu.integer) node conv)
    (save : Core.Run (Next (Step img perm exec syscall))
      (fun c => inDom Person.Program.Caller.Plans.ConvSave.domain c.cpu.integer) conv saved)
    (body : Core.Run (Next (Step img perm exec syscall))
      (fun c => Person.Program.Tensor.EvalPrefix.domain c.cpu) saved setup)
    (ordinaryTargets : ∀ {u v}, Core.Steps (Next (Step img perm exec syscall))
        (fun c => Person.Program.Tensor.EvalPrefix.domain c.cpu) saved u →
      Person.Program.Tensor.EvalPrefix.localPc u.cpu.integer → Next (Step img perm exec syscall) u v →
      Person.Program.Tensor.EvalPrefix.domain v.cpu → Person.Program.Tensor.EvalPrefix.boundary v.cpu.integer)
    (tensor : ∀ {u}, Core.Steps (Next (Step img perm exec syscall))
        (fun c => Person.Program.Tensor.EvalPrefix.domain c.cpu) saved u →
      u.cpu.integer.pc = 0x909c8 → Nonempty (Person.Program.Tensor.EvalPrefix.ShapeEvidence u.cpu.integer))
    (quantized : ∀ {u}, Core.Steps (Next (Step img perm exec syscall))
        (fun c => Person.Program.Tensor.EvalPrefix.domain c.cpu) saved u →
      u.cpu.integer.pc = 0x8dd8c → u.cpu.integer.exit = none ∧
      aligned (u.cpu.integer.reg 1) 4 ∧ u.cpu.integer.reg 10 = u.cpu.integer.reg 2 + 192)
    (setupPc : setup.cpu.integer.pc = 0x8bde0) (setupLive : setup.cpu.integer.exit = none)
    (setupLink : aligned (setup.cpu.integer.reg 1) 4)
    (outgoing : Core.Run (Next (Step img perm exec syscall))
      (fun c => HotCallPC c.cpu.integer) setup hot) :
    HotCall saved.cpu.integer hot.cpu.integer ∧
      read64 hot.cpu.integer.mem (hot.cpu.integer.reg 2 + 312) = 0x89f44 ∧
      read64 hot.cpu.integer.mem (hot.cpu.integer.reg 2 + 304) = conv.cpu.integer.reg 8 := by
  obtain ⟨convPc, dispatcherLink, convLive⟩ :=
    dispatch_from_node image pc live link absent registered dispatch
  have pushed := conv_save_process image convPc convLive (by rw [dispatcherLink]; decide) save
  have call := conv_prefix_to_hot_call image pushed.pc body ordinaryTargets tensor quantized
    setupPc setupLive setupLink outgoing
  refine ⟨call, ?_, ?_⟩
  · rw [call.sp]
    have bytes : ∀ i < 8, hot.cpu.integer.mem (saved.cpu.integer.reg 2 + 312 + BitVec.ofNat 64 i) =
        saved.cpu.integer.mem (saved.cpu.integer.reg 2 + 312 + BitVec.ofNat 64 i) := by
      intro i hi
      have byte := call.frame (8 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at byte
      simpa only [BitVec.add_assoc, show (304 : Word) + 8#64 = 312 by decide] using byte
    exact (preserves_saved_word bytes).trans (pushed.link.trans dispatcherLink)
  · rw [call.sp]
    exact (preserves_saved_word (fun i hi => call.frame i (by omega))).trans pushed.object


/-- The checked outgoing call provides the exact return address and
control state required by the existing typed entry rules. -/
theorem entry_of_hot_call {saved hot : State} (call : HotCall saved hot)
    (stack : aligned (saved.reg 2) 16) :
    Entry Person.ConvHot.Drc Person.ConvHot.ec hot := by
  refine ⟨call.pc, call.live, ?_, ?_, ?_⟩
  · change ¬ Person.ConvHot.Drc.mem (hot.reg 1)
    rw [call.link]
    decide +kernel
  · change aligned (hot.reg 1) 4
    rw [call.link]
    decide
  · change aligned (hot.reg 2) 16
    rw [call.sp]
    exact stack


/-- The original typed convolution completes inside its actual Linux
mapping. This is a local original-side guarantee, independent of the
candidate, whole-process coverage, and observational equivalence. -/
theorem original_typed_call_completes {OS : Type} {model : Model OS} {choose : Selector OS}
    {l : Config OS} {a} (T : Typed.TokEnv)
    (entry : Entry Person.ConvHot.Drc Person.ConvHot.ec l.cpu.integer)
    (pre : (Person.Conv.Original.Exit.σL.spec T).pre a l.cpu.integer)
    (mapped : ((Person.Conv.Original.Exit.σL.spec T).perm a l.cpu.integer).le (model.permissions l.os))
    (exec : ∀ u, inDom Person.ConvHot.Drc u →
      (∃ i, Person.Conv.FinalImage.cLc.instr u.pc = some i) → model.executable l.os u.pc .ordinary) :
    ∃ u : State,
      Core.Steps (Execution.step (machine model Person.Program.Original.imgL choose)) Execution.running
        (.current l) (.current {l with cpu := {l.cpu with integer := u}}) ∧
      (Person.Conv.Original.Exit.σL.spec T).Done a l.cpu.integer u := by
  obtain ⟨u, run, done⟩ := Core.Exec.run (Person.Conv.Original.Exit.execDoneTop T entry pre)
  have steps := NoCompiler.ISA.RV64.Rel.Replacement.Untyped.steps_of_run (fun _ h => h) run
  exact ⟨u, lift_bound_steps Person.Conv.FinalImage.bindL steps
    (original_replay_access T entry pre mapped exec), done⟩

end Person.Program.Linux
