import PersonScan.FirstMapCell
import Person.Fast.LeftCellReplay
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Lift the bounded original cell prefix from the common data view to
the actual original Linux process. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder NoCompiler.Deployment.Linux
open Person.Fast
open Person.Conv.FinalImage (cLc)
open Person.ConvHot (Drc)
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ)

theorem left_dot_start_process {OS : Type} {model : Model OS} {choose : Selector OS}
    {l : Config OS} {common head finish : State} {Z : Word → Prop}
    {w : Nat → Word} {N k n : Nat} {a}
    (T : Typed.TokEnv)
    (entry : Entry Drc Person.ConvHot.ec l.cpu.integer)
    (pre : (Person.Conv.Original.Exit.σL.spec T).pre a l.cpu.integer)
    (reads : ∀ x, ((Person.Conv.Original.Exit.σL.spec T).perm a l.cpu.integer).readable x → ¬ Z x)
    (data : AgZ Z l.cpu.integer common)
    (prelude : Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) common head)
    (inv : DisjointLeftVisit.spec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N k head)
    (ra : aligned (head.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) n head finish)
    (mapped : ((Person.Conv.Original.Exit.σL.spec T).perm a l.cpu.integer).le (model.permissions l.os))
    (executable : ∀ u, inDom Drc u →
      (∃ i, cLc.instr u.pc = some i) → model.executable l.os u.pc .ordinary) :
    ∃ (u : Config OS) (viewed : State) (m : Nat),
      Core.Steps (Execution.step (machine model Person.Program.Original.imgL choose)) Execution.running
        (.current l) (.current u) ∧
      AgZ Z u.cpu.integer viewed ∧ LeftCellReplay.DotStart head viewed ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) m viewed finish ∧ m < n ∧
      Core.Exec (Step cLc ((Person.Conv.Original.Exit.σL.spec T).perm a l.cpu.integer))
        (inDom Drc) ((Person.Conv.Original.Exit.σL.spec T).Done a l.cpu.integer) u.cpu.integer := by
  obtain ⟨u, m, post, took, tail, shorter⟩ := LeftCellReplay.dot_start_of_inv inv ra run
  obtain ⟨v, physical, related, typed⟩ := original_nest_on_elf (choose := choose) T entry pre reads
    (.refl _) data (prelude.trans took) mapped executable
  exact ⟨v, u, m, physical, related, post, tail, shorter, typed⟩


/-- Start the original dot loop from a typed, guarded convolution entry
in the common data view. The retained typed execution is over the real
original memory and remains available for the continuation. -/
theorem left_entry_to_dot_process {OS : Type} {model : Model OS} {choose : Selector OS}
    {l : Config OS} {common finish : State} {Z : Word → Prop}
    {ι : Typed.Val} {F : Typed.TokFp}
    (T : Typed.TokEnv)
    (entry : Entry Drc Person.ConvHot.ec l.cpu.integer)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F l.cpu.integer)
    (guard : Person.ConvGuard.Guard common)
    (reads : ∀ x, ((Person.Conv.Original.Exit.σL.spec T).perm (ι, F) l.cpu.integer).readable x → ¬ Z x)
    (data : AgZ Z l.cpu.integer common)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l.cpu.integer 2384).mem x)
    (stackLo : 2384 ≤ (l.cpu.integer.reg 2).toNat)
    (stackHi : (l.cpu.integer.reg 2).toNat ≤ 0x1000000000000000)
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) l.cpu.integer finish)
    (mapped : ((Person.Conv.Original.Exit.σL.spec T).perm (ι, F) l.cpu.integer).le (model.permissions l.os))
    (executable : ∀ u, inDom Drc u →
      (∃ i, cLc.instr u.pc = some i) → model.executable l.os u.pc .ordinary) :
    ∃ (u : Config OS) (viewed viewedFinish : State),
      u.cpu.integer.pc = 0x8d794 ∧
      Core.Steps (Execution.step (machine model Person.Program.Original.imgL choose)) Execution.running
        (.current l) (.current u) ∧
      AgZ Z u.cpu.integer viewed ∧ AgZ Z finish viewedFinish ∧
      Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) viewed viewedFinish ∧
      Core.Exec (Step cLc ((Person.Conv.Original.Exit.σL.spec T).perm (ι, F) l.cpu.integer))
        (inDom Drc) ((Person.Conv.Original.Exit.σL.spec T).Done (ι, F) l.cpu.integer) u.cpu.integer := by
  obtain ⟨viewedFinish, viewedRun, finalAgree⟩ :=
    Heads.original_on_candidate_data (a := (ι, F)) T entry pre reads data run
  obtain ⟨_, counted⟩ := viewedRun.toN
  have link : l.cpu.integer.reg 1 = common.reg 1 := data.reg (some 1) rfl
  have sp : l.cpu.integer.reg 2 = common.reg 2 := data.reg (some 2) rfl
  have viewedEntry : Entry Drc Person.ConvHot.ec common := by
    refine ⟨(NoCompiler.ISA.RV64.Rel.Replacement.Congr.agz_pc data).symm.trans entry.pc,
      (NoCompiler.ISA.RV64.Rel.Replacement.Congr.agz_exit data).symm.trans entry.live, ?_, ?_, ?_⟩
    · rw [← link]; exact entry.ret
    · rw [← link]; exact entry.retAligned
    · rw [← sp]; exact entry.sp
  have viewedPre := Person.Conv.FastPath.CandidatePre.pre_agz T pre
    (fun c hc x hx => reads x (Person.Conv.FastPath.CandidatePre.fp_readable _ T hc hx)) data
  have viewedLayout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion common 2384).mem x := by
    simpa only [NoCompiler.ISA.RV64.Spec.stackRegion, ← sp] using layout
  obtain ⟨head, _, ⟨⟨pc, rank⟩, frame, _, saved, params, inputs, shape, remaining⟩,
    prelude, tail, _⟩ := LeftTypedHead.typed_guarded_rank_zero T viewedEntry viewedPre guard counted
  obtain ⟨_, _, inv⟩ := left_nest_head viewedEntry viewedPre guard pc rank frame saved params
    inputs shape remaining viewedLayout (sp ▸ stackLo) (sp ▸ stackHi)
  have sameLink : head.reg 1 = common.reg 1 := remaining.2.2 (1, common.reg 1) (by simp)
  have alignedHead : aligned (head.reg 1) 4 := by rw [sameLink]; exact viewedEntry.retAligned
  obtain ⟨u, viewed, _, path, agreement, post, rest, _, typed⟩ :=
    left_dot_start_process (choose := choose) (a := (ι, F)) T entry pre reads data
      prelude inv alignedHead tail mapped executable
  exact ⟨u, viewed, viewedFinish, (NoCompiler.ISA.RV64.Rel.Replacement.Congr.agz_pc agreement).trans post.1.1,
    path, agreement, finalAgree, Core.Run.ofN rest, typed⟩

/-- Use the original loop and call certificates with the cut's modular
nonoverlap facts. The already checked segment rules reconstruct the next
cut or exit, and expose the value evidence for the output address. -/
def leftNestReplay : Reorder.Spec := { L.certSpec with
  C := DisjointLeftVisit.spec.C
  tab := DisjointLeftVisit.descriptorLoadRows ++ DisjointLeftVisit.loadFrameRows ++
    DisjointLeftVisit.rawLoadFrameRows ++ (DisjointLeftVisit.descriptorOutputLoadRows ++ L.certSpec.tab)
  tabOk := ((DisjointLeftVisit.descriptorLoadRows_ok.append DisjointLeftVisit.loadFrameRows_ok).append
    DisjointLeftVisit.rawLoadFrameRows_ok).append
    (DisjointLeftVisit.descriptorOutputLoadRows_ok.append L.certSpec.tabOk) }


theorem left_nest_visit_of_check
    (checked : leftNestReplay.check NoCompiler.ISA.RV64.Rel.Lowered.isa DisjointLeftVisit.segmentDec cLc Drc = true)
    {w : Nat → Word} {N k n : Nat} {s finish : State}
    (inv : DisjointLeftVisit.spec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N k s)
    (bound : k < N)
    (run : Core.Run.N (PairCellReorder.mach.step cLc) (PairCellReorder.mach.inD Drc) n s finish) :
    ∃ u m, m < n ∧
      Core.Run.N (PairCellReorder.mach.step cLc) (PairCellReorder.mach.inD Drc) m u finish ∧
      Core.Steps (PairCellReorder.mach.step cLc) (PairCellReorder.mach.inD Drc) s u ∧
      (∀ a, a ∉ DisjointLeftVisit.spec.addrs PairCellReorder.mach s →
        ¬ DisjointLeftVisit.spec.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w a → u.mem a = s.mem a) ∧
      leftNestReplay.SegEnd PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa
        DisjointLeftVisit.segmentDec cLc Drc w s u ∧
      (k + 1 < N → DisjointLeftVisit.spec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N (k + 1) u) ∧
      (k + 1 = N → DisjointLeftVisit.spec.Exit PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w u) := by
  have calls : Gen.CallsOk PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa.ra
      (leftNestReplay.cfg NoCompiler.ISA.RV64.Rel.Lowered.isa cLc Drc) := by
    intro C member
    change C ∈ [Person.RqContract.callL] at member
    cases List.mem_singleton.mp member
    exact Person.Conv.FinalImage.callL
  exact spec_seg (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) DisjointLeftVisit.segmentDec_sound
    checked calls w N k s n finish inv bound run

end Person.Program.Linux
