import Person.Program.Linux.Final
import Person.Fast.CandidateBodyFrame
import Person.Fast.LeftTypedHead
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Transfer the left nest path in the common data view back to the original
ELF. The viewed states are used only by the relational checker. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ agz_inDom agz_pc agz_exit step_congrZ)
open Person.Conv.FinalImage (cLc)
open Person.ConvHot (Drc)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)

private theorem typed_after_prefix {P : Perm} {Q : State → Prop} {s u : State}
    (exec : Core.Exec (Step cLc P) (inDom Drc) Q s)
    (took : Core.Steps (stepOf cLc) (inDom Drc) s u) :
    Core.Exec (Step cLc P) (inDom Drc) Q u := by
  induction took with
  | refl => exact exec
  | step inside first _ ih =>
    cases exec with
    | done stopped => exact (stopped.1 inside).elim
    | step _ someStep next =>
      obtain ⟨_, permitted⟩ := someStep
      exact ih (next _ (permitted.restrict first))

private theorem original_steps_of_view {P : Perm} {Q : State → Prop} {Z : Word → Prop}
    {u a b : State} (read : ∀ x, P.readable x → ¬ Z x)
    (exec : Core.Exec (Step cLc P) (inDom Drc) Q u)
    (related : AgZ Z u a)
    (viewed : Core.Steps (stepOf cLc) (inDom Drc) a b) :
    ∃ v, Core.Steps (stepOf cLc) (inDom Drc) u v ∧
      AgZ Z v b ∧ Core.Exec (Step cLc P) (inDom Drc) Q v := by
  induction viewed generalizing u with
  | refl => exact ⟨u, .refl _, related, exec⟩
  | @step a a' _ inside step _ ih =>
    have live : inDom Drc u := (agz_inDom related).mpr inside
    cases exec with
    | done stopped => exact (stopped.1 live).elim
    | step _ someStep next =>
      obtain ⟨u', permitted⟩ := someStep
      obtain ⟨matched, viewedStep, agreement⟩ :=
        step_congrZ read permitted (Person.Conv.Code.hneL _ live) related
      have same := Person.Conv.Compose.det_stepOf Person.Conv.Code.hneL a matched a' inside
        (viewedStep.mono (Machine.Perm.le_top _)) step
      obtain ⟨v, path, finalAgree, finalExec⟩ := ih (next u' permitted) (same ▸ agreement)
      exact ⟨v, .step live (permitted.mono (Machine.Perm.le_top _)) path, finalAgree, finalExec⟩

/-- The original prelude supplies the real head. A left nest path proved
over candidate data then determines a path in the original Linux process,
with the original typed return contract still available at the new cut. -/
theorem original_nest_on_elf {OS : Type} {model : Model OS} {choose : Selector OS}
    {l : Config OS} {head first last : State} {Z : Word → Prop} {a}
    (T : Typed.TokEnv)
    (entry : Entry Drc Person.ConvHot.ec l.cpu.integer)
    (pre : (Person.Conv.Original.Exit.σL.spec T).pre a l.cpu.integer)
    (reads : ∀ x, ((Person.Conv.Original.Exit.σL.spec T).perm a l.cpu.integer).readable x → ¬ Z x)
    (took : Core.Steps (stepOf cLc) (inDom Drc) l.cpu.integer head)
    (related : AgZ Z head first)
    (nest : Core.Steps (stepOf cLc) (inDom Drc) first last)
    (mapped : ((Person.Conv.Original.Exit.σL.spec T).perm a l.cpu.integer).le (model.permissions l.os))
    (executable : ∀ u, inDom Drc u →
      (∃ i, cLc.instr u.pc = some i) → model.executable l.os u.pc .ordinary) :
    ∃ v : Config OS, Core.Steps (Execution.step (machine model Person.Program.Original.imgL choose))
        Execution.running (.current {l with cpu := {l.cpu with integer := head}}) (.current v) ∧
      AgZ Z v.cpu.integer last ∧
      Core.Exec (Step cLc ((Person.Conv.Original.Exit.σL.spec T).perm a l.cpu.integer))
        (inDom Drc) ((Person.Conv.Original.Exit.σL.spec T).Done a l.cpu.integer) v.cpu.integer := by
  have typed := typed_after_prefix (Person.Conv.Original.Exit.execDone T entry pre) took
  obtain ⟨v, path, agree, tail⟩ := original_steps_of_view reads typed related nest
  have access := original_replay_access (model := model) T entry pre mapped executable
  let start := {l with cpu := {l.cpu with integer := head}}
  have accessAtHead : ReplayAccess cLc Drc model.permissions model.executable start :=
    fun u w reached inside step => access u w (took.trans reached) inside step
  exact ⟨{l with cpu := {l.cpu with integer := v}},
    lift_bound_steps Person.Conv.FinalImage.bindL path accessAtHead, agree, tail⟩

/-- Replay the left prelude in common data and recover the corresponding
original process path. At the successful cut the viewed rank is zero.
The returned suffix starts at exactly the viewed state used by that proof. -/
theorem original_rank_zero_view {OS : Type} {model : Model OS} {choose : Selector OS}
    {l : Config OS} {common finish : State} {Z : Word → Prop} {a}
    (T : Typed.TokEnv)
    (entry : Entry Drc Person.ConvHot.ec l.cpu.integer)
    (pre : (Person.Conv.Original.Exit.σL.spec T).pre a l.cpu.integer)
    (reads : ∀ x, ((Person.Conv.Original.Exit.σL.spec T).perm a l.cpu.integer).readable x → ¬ Z x)
    (data : AgZ Z l.cpu.integer common)
    (run : Core.Run (stepOf cLc) (inDom Drc) l.cpu.integer finish)
    (mapped : ((Person.Conv.Original.Exit.σL.spec T).perm a l.cpu.integer).le (model.permissions l.os))
    (executable : ∀ u, inDom Drc u →
      (∃ i, cLc.instr u.pc = some i) → model.executable l.os u.pc .ordinary) :
    ∃ (u : Config OS) (v viewedFinish : State),
      (∃ cut ∈ Person.Fast.LPrelude.cuts, v.pc = cut.1) ∧
      (v.pc = 0x8d69c → ∀ w : Nat → Word,
        Person.Generated.Replay.Certificate.replayCert.R.left.rank.eval (Rel.regN v) v.mem w = 0) ∧
      Core.Steps (Execution.step (machine model Person.Program.Original.imgL choose)) Execution.running
        (.current l) (.current u) ∧
      AgZ Z u.cpu.integer v ∧
      Core.Run (stepOf cLc) (inDom Drc) v viewedFinish ∧ AgZ Z finish viewedFinish := by
  obtain ⟨viewedFinish, viewRun, finalAgree⟩ :=
    Person.Conv.FastPath.Prelude.Heads.original_on_candidate_data T entry pre reads data run
  obtain ⟨n, counted⟩ := viewRun.toN
  have pc := (agz_pc data).symm.trans entry.pc
  have live := (agz_exit data).symm.trans entry.live
  have ra : l.cpu.integer.reg 1 = common.reg 1 := data.reg (some 1) rfl
  obtain ⟨v, _, ⟨cut, zero⟩, took, tail, _⟩ :=
    Person.Fast.LeftRankZero.prefix_rank pc live (ra ▸ entry.retAligned) counted
  obtain ⟨u, path, agree, _⟩ := original_nest_on_elf (choose := choose)
    T entry pre reads (.refl _) data took mapped executable
  exact ⟨u, v, viewedFinish, cut, zero, path, agree, Core.Run.ofN tail, finalAgree⟩

/-- The typed guarded entry selects the successful left cut in the
common data view and reaches the corresponding physical original state. -/
theorem original_typed_rank_zero_view {OS : Type} {model : Model OS} {choose : Selector OS}
    {l : Config OS} {common finish : State} {Z : Word → Prop} {ι : Typed.Val} {F : Typed.TokFp}
    (T : Typed.TokEnv)
    (entry : Entry Drc Person.ConvHot.ec l.cpu.integer)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F l.cpu.integer)
    (guard : Person.ConvGuard.Guard common)
    (reads : ∀ x, ((Person.Conv.Original.Exit.σL.spec T).perm (ι, F) l.cpu.integer).readable x → ¬ Z x)
    (data : AgZ Z l.cpu.integer common)
    (run : Core.Run (stepOf cLc) (inDom Drc) l.cpu.integer finish)
    (mapped : ((Person.Conv.Original.Exit.σL.spec T).perm (ι, F) l.cpu.integer).le (model.permissions l.os))
    (executable : ∀ u, inDom Drc u →
      (∃ i, cLc.instr u.pc = some i) → model.executable l.os u.pc .ordinary) :
    ∃ (u : Config OS) (v viewedFinish : State),
      v.pc = 0x8d69c ∧
      (∀ w : Nat → Word, Person.Generated.Replay.Certificate.replayCert.R.left.rank.eval (Rel.regN v) v.mem w = 0) ∧
      (∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion common 352).mem x → v.mem x = common.mem x) ∧
      Person.ConvE2E.KeptL common v ∧ Person.Fast.LeftSharedSlots.Holds common v ∧
      Person.Fast.LeftGuardReplay.SavedParameters common v ∧
      Person.Fast.LeftGuardReplay.InputShapeRegisters common v ∧
      Person.Fast.LeftGuardReplay.SavedShape common v ∧
      Person.Fast.LeftGuardReplay.RemainingPins common v ∧
      Core.Steps (Execution.step (machine model Person.Program.Original.imgL choose)) Execution.running
        (.current l) (.current u) ∧
      AgZ Z u.cpu.integer v ∧
      Core.Run (stepOf cLc) (inDom Drc) v viewedFinish ∧ AgZ Z finish viewedFinish := by
  obtain ⟨viewedFinish, viewRun, finalAgree⟩ :=
    Person.Conv.FastPath.Prelude.Heads.original_on_candidate_data (a := (ι, F)) T entry pre reads data run
  obtain ⟨n, counted⟩ := viewRun.toN
  have ra : l.cpu.integer.reg Reg.ra = common.reg Reg.ra := data.reg (some Reg.ra) rfl
  have sp : l.cpu.integer.reg Reg.sp = common.reg Reg.sp := data.reg (some Reg.sp) rfl
  have virtualEntry : Entry Drc Person.ConvHot.ec common := by
    refine ⟨(agz_pc data).symm.trans entry.pc, (agz_exit data).symm.trans entry.live, ?_, ?_, ?_⟩
    · rw [← ra]; exact entry.ret
    · rw [← ra]; exact entry.retAligned
    · rw [← sp]; exact entry.sp
  have virtualPre := Person.Conv.FastPath.CandidatePre.pre_agz T pre
    (fun c hc x hx => reads x (Person.Conv.FastPath.CandidatePre.fp_readable Person.Conv.FastPath.CandidatePre.σL T hc hx)) data
  obtain ⟨v, _, ⟨⟨cut, zero⟩, frame, kept, shared, params, inputs, shape, remaining⟩, took, tail, _⟩ :=
    Person.Fast.LeftTypedHead.typed_guarded_rank_zero T virtualEntry virtualPre guard counted
  obtain ⟨u, path, agree, _⟩ := original_nest_on_elf (choose := choose) (a := (ι, F))
    T entry pre reads (.refl _) data took mapped executable
  exact ⟨u, v, viewedFinish, cut, zero, frame, kept, shared, params, inputs, shape, remaining, path, agree, Core.Run.ofN tail, finalAgree⟩

/-- Lift the candidate body to the actual Linux mappings and retain its
frame from body entry, including the pack buffer and scratch writes. -/
theorem candidate_body_on_elf {OS : Type} {model : Model OS} {choose : Selector OS}
    {r : Config OS} {finish : State} {n : Nat}
    (pc : r.cpu.integer.pc = 0x10e31c) (live : r.cpu.integer.exit = none)
    (link : aligned (r.cpu.integer.reg 1) 4)
    (sp : r.cpu.integer.reg 2 < 0x1000000000000000)
    (bounds : Person.Conv.FastPath.Prelude.Heads.PackBounds r.cpu.integer)
    (run : Core.Run.N (stepOf Person.Conv.FinalImage.cRcF) (inDom Drc) n r.cpu.integer finish)
    (access : ReplayAccess Person.Conv.FinalImage.cRcF Drc model.permissions model.executable r) :
    ∃ v : Config OS,
      ((∃ ρ t, Person.Conv.FastPath.Prelude.InitialMap.Ready ρ t ∧ Person.Conv.FastPath.Prelude.InitialMap.RankZero ρ t v.cpu.integer ∧
        t.reg 2 = r.cpu.integer.reg 2 ∧ Person.Fast.PackSlots.Values r.cpu.integer t ∧
        NoCompiler.Machine.MemoryFrame (⟨r.cpu.integer.reg 2, 136⟩ :: Person.Conv.FastPath.Prelude.InitialMap.scratch (t.reg 2) ++
          Person.Conv.FastPath.Prelude.InitialMap.packRegion ρ) r.cpu.integer.mem v.cpu.integer.mem) ∨
        (Person.Conv.FastPath.Prelude.InitialMap.Alternate v.cpu.integer ∧
          ¬ Person.Fast.CandidateBodyFrame.BodySelection r.cpu.integer ∧
          NoCompiler.Machine.MemoryFrame [⟨r.cpu.integer.reg 2, 136⟩] r.cpu.integer.mem v.cpu.integer.mem)) ∧
      Core.Steps (Execution.step (machine model Person.ConvHot.imgR choose))
        Execution.running (.current r) (.current v) ∧
      ∃ m < n, Core.Run.N (stepOf Person.Conv.FinalImage.cRcF) (inDom Drc) m v.cpu.integer finish := by
  have high : (r.cpu.integer.reg 2).toNat < 2 ^ 60 := BitVec.lt_def.mp sp
  have nowrap : (r.cpu.integer.reg 2).toNat + 136 < 2 ^ 64 := by omega
  have layout := Person.Conv.FastPath.Prelude.Heads.body_layout_of_pack_bounds link sp bounds
  obtain ⟨v, m, framed, took, smaller, tail⟩ :=
    Person.Fast.CandidateBodyFrame.body_to_rank_zero pc live link nowrap layout run
  exact ⟨{r with cpu := {r.cpu with integer := v}}, framed,
    lift_bound_steps Person.Conv.FinalImage.bindR took access, m, smaller, tail⟩

#print axioms original_nest_on_elf
#print axioms original_rank_zero_view
#print axioms original_typed_rank_zero_view
#print axioms candidate_body_on_elf
end Person.Program.Linux
