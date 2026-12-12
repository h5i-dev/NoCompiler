import PersonScan.FirstMapCell
import PersonScan.TypedPackLinux
import Person.Conv.Candidate
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The disjoint cut's rank-zero heads, from conv's entry (function level)

`paired_rank_zero_heads` without the Linux process: from one entry state `s` (conv's LP64 entry,
the original's typed precondition, the guard true, the buffers outside the candidate's stack
frame), the original reaches `DisjointLeftVisit.spec`'s rank-zero cut and the candidate reaches
`rightNestSpec`'s, with the same block words and memories equal outside the comparison zone.
The candidate map spec's filter fact (below or above the stack window) is `FilterClear`, from the
typed contract. -/

namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
open Person.Conv.FinalImage (cLc cRcF)
open Person.ConvHot (Drc ec)

theorem agz_self (s : State) : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ (fun _ => False) s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

private theorem within_setup {s : State} {off count : Nat} {x : Word}
    (fits : off + count ≤ 2288)
    (hit : (⟨s.reg 2 - 2288 + BitVec.ofNat 64 off, count⟩ : Region).mem x) :
    (NoCompiler.ISA.RV64.Spec.stackRegion s 2288).mem x := by
  change (x - (s.reg 2 - 2288 + BitVec.ofNat 64 off)).toNat < count at hit
  change (x - (s.reg 2 - 2288)).toNat < 2288
  have sum : x - (s.reg 2 - 2288) =
      (x - (s.reg 2 - 2288 + BitVec.ofNat 64 off)) + BitVec.ofNat 64 off := by
    bv_omega
  rw [sum, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The original's head**: the prelude to the disjoint cut at rank 0. -/
theorem left_head_plain (T : Typed.TokEnv) {ι : Typed.Val} {F : Typed.TokFp} {s finish : State}
    (entry : Entry Drc ec s) (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s)
    (guard : Person.ConvGuard.Guard s)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (stackLo : 2384 ≤ (s.reg 2).toNat) (stackHi : (s.reg 2).toNat ≤ 2 ^ 60)
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s finish) :
    ∃ l0, Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s l0 ∧
      Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) l0 finish ∧
      (∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem x → l0.mem x = s.mem x) ∧
      Person.ConvE2E.KeptL s l0 ∧ aligned (l0.reg 1) 4 ∧
      ∃ N, 0 < N ∧ Person.Fast.DisjointLeftVisit.spec.Inv Person.Conv.FastPath.Reorder.PairCell.mach
        NoCompiler.ISA.RV64.Rel.Lowered.isa (Person.Fast.FirstCellInputs.blockWords s) N 0 l0 := by
  obtain ⟨_, counted⟩ := run.toN
  obtain ⟨head, _, ⟨⟨pc, rank⟩, frame, kept, saved, params, inputs, shape, remaining⟩,
    prelude, tail, _⟩ := Person.Fast.LeftTypedHead.typed_guarded_rank_zero T entry pre guard counted
  obtain ⟨N, pos, inv⟩ := left_nest_head entry pre guard pc rank frame saved params inputs shape
    remaining layout stackLo (Nat.le_trans stackHi (by decide))
  have sameLink : head.reg 1 = s.reg 1 := remaining.2.2 (1, s.reg 1) (by simp)
  exact ⟨head, prelude, Core.Run.ofN tail, frame, kept,
    by rw [sameLink]; exact entry.retAligned, N, pos, inv⟩

/-- **The candidate's head**: the jump, the patch and the guard, the body's setup and pack to
    the disjoint cut at rank 0 (`0x10e4a4`). -/
theorem right_head_plain (T : Typed.TokEnv) {ι : Typed.Val} {F : Typed.TokFp} {s finish : State}
    (entry : Entry Drc ec s) (hh : Person.ConvGuard.Hyp s) (guard : Person.ConvGuard.Guard s)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (stackLo : 2384 ≤ (s.reg 2).toNat) (stackHi : (s.reg 2).toNat ≤ 2 ^ 60)
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) s finish) :
    ∃ body v, Person.ConvGuard.EndFacts s body ∧
      NoCompiler.Machine.MemoryFrame [NoCompiler.ISA.RV64.Spec.stackRegion body 2288] body.mem v.mem ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) s v ∧
      Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) v finish ∧ aligned (v.reg 1) 4 ∧
      ∃ N, 0 < N ∧ rightNestSpec.Inv Person.Conv.FastPath.Reorder.PairCell.mach NoCompiler.ISA.RV64.Rel.Lowered.isa
        (Person.Fast.FirstCellInputs.blockWords s) N 0 v := by
  obtain ⟨body, toBody, ef⟩ := Person.Conv.Candidate.to_body entry hh guard
  have runB := Person.Conv.Compose.run_suffix
    (Person.Conv.Candidate.det_of_noEcall Person.Conv.Candidate.noEcallR) toBody run
  obtain ⟨_, counted⟩ := runB.toN
  have husp : body.reg Reg.sp = s.reg Reg.sp + (0#64 - 96#64) := ef.sp
  obtain ⟨hD8, hD, hOD, hOD2⟩ := Person.Conv.FastPath.CandidatePre.guard_iota T pre guard
  have preB := Person.Conv.FastPath.CandidatePre.pre_body T pre layout stackLo stackHi hD8 hD hOD hOD2 husp
    ef.args ef.frame (fun k hk => by rw [husp]; exact ef.stackArgs k hk)
  have entryB : Entry Person.Conv.FastPath.CandidateBody.DmB 0x10e2e0 body := by
    refine ⟨ef.pc, ef.live, ?_, ?_, ?_⟩
    · rw [show body.reg Reg.ra = 0x10e078#64 from ef.ra]; exact Person.Conv.FastPath.CandidateBody.ret_out
    · rw [show body.reg Reg.ra = 0x10e078#64 from ef.ra]; decide
    · rw [husp]; have h := entry.sp; unfold aligned at h ⊢; bv_omega
  obtain ⟨u, _, ⟨bodyPC, live, link, shape, _, sp, args, frame⟩, setup, tail, _⟩ :=
    Person.Fast.SetupShape.setup_input_frame entryB.pc entryB.live entryB.retAligned counted
  have bodySP : u.reg 2 < 0x1000000000000000 := by
    have hb : body.reg 2 = s.reg 2 + (0#64 - 96#64) := husp
    rw [sp, hb]; bv_omega
  have clear := Person.Fast.FilterClear.filter_clear pre guard layout stackLo
    (Nat.le_trans stackHi (by decide)) preB
    (fun _ h => Person.Conv.FastPath.CandidatePre.shift_other h)
    (by have hb : body.reg 2 = s.reg 2 + (0#64 - 96#64) := husp; rw [hb]; bv_omega)
  have bounds := Person.Fast.SetupShape.pack_bounds_after_setup preB shape sp frame bodySP
    (by exact args 6 (by decide)) clear
  have high : (u.reg 2).toNat < 2 ^ 60 := BitVec.lt_def.mp bodySP
  have nowrap136 : (u.reg 2).toNat + 136 < 2 ^ 64 := by omega
  have link' : aligned (u.reg 1) 4 := link.symm ▸ entryB.retAligned
  have layoutB := Person.Conv.FastPath.Prelude.Heads.body_layout_of_pack_bounds link' bodySP bounds
  obtain ⟨v, _, framed, took, _, tail'⟩ :=
    Person.Fast.CandidateBodyFrame.body_to_rank_zero bodyPC live link' nowrap136 layoutB tail
  have selection : Person.Fast.CandidateBodyFrame.BodySelection u :=
    Person.Fast.SetupShape.body_selection_after_setup preB shape (args 5 (by decide)) sp frame bodySP
  rcases framed with ⟨ρ, t, ready, zero, packSP, values, writes⟩ | ⟨_, excluded, _⟩
  · have origin : CandidateBodyOrigin body v :=
      .inl ⟨u, ρ, t, ready, zero, sp, packSP, args, frame, values⟩
    have frameB : NoCompiler.Machine.MemoryFrame [NoCompiler.ISA.RV64.Spec.stackRegion body 2288] body.mem v.mem := by
      have setupFrame : NoCompiler.Machine.MemoryFrame [NoCompiler.ISA.RV64.Spec.stackRegion body 2288] body.mem u.mem := by
        intro y out
        exact frame y (fun hy => out ⟨_, List.mem_singleton_self _, hy⟩)
      intro x outside
      have noStack (hit : (NoCompiler.ISA.RV64.Spec.stackRegion body 2288).mem x) : False :=
        outside ⟨_, List.mem_singleton_self _, hit⟩
      have noPrefix (hit : (⟨u.reg 2, 136⟩ : Region).mem x) : False := by
        rw [sp] at hit
        exact noStack (within_setup (off := 0) (count := 136) (by decide) (by simpa using hit))
      apply Eq.trans _ (setupFrame x outside)
      apply writes
      rintro ⟨region, member, hit⟩
      change region ∈ (⟨u.reg 2, 136⟩ :: Person.Conv.FastPath.Prelude.InitialMap.scratch (t.reg 2) ++
        Person.Conv.FastPath.Prelude.InitialMap.packRegion ρ) at member
      simp only [List.mem_cons, List.mem_append] at member
      rcases member with (rfl | scratch) | packed
      · exact noPrefix hit
      · cases List.mem_singleton.mp scratch
        rw [packSP, sp] at hit
        exact noStack (within_setup (off := 72) (count := 56) (by decide) hit)
      · cases List.mem_singleton.mp packed
        rw [zero.baseEq, packSP, sp] at hit
        exact noStack (within_setup (off := 136) (count := 8 * (Person.Conv.FastPath.Prelude.InitialMap.J.NN ρ).toNat)
          (by have := zero.bound; omega) hit)
    obtain ⟨N, pos, inv⟩ := right_nest_head origin zero.pc entry ef pre guard (agz_self s)
      (fun _ _ h => h) layout stackLo (Nat.le_trans stackHi (by decide))
    have vLink : aligned (v.reg 1) 4 := zero.link ▸ ready.alignedLink
    exact ⟨body, v, ef, frameB, toBody.trans (setup.trans took), Core.Run.ofN tail', vLink, N, pos, inv⟩
  · exact (excluded selection).elim

#print axioms left_head_plain
#print axioms right_head_plain

end Person.Program.Linux
