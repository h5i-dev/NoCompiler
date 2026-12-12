import Person.Conv.FastPath.Prelude.ReplayEndpoints
import Person.Conv.FastPath.Prelude.InitialMap
import Person.Conv.FastPath.Prelude.Frame
import Person.Conv.FastPath.Kept
import Person.Conv.Original.Exit
import Person.Conv.FastPath.CandidateExit
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Exact-image convolution prelude endpoints and their frame agreement. -/
set_option maxHeartbeats 2500000

namespace Person.Conv.FastPath.Prelude.Heads
open Person.Fast
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Logic
open Person.Conv.FinalImage (cLc cRcF)
open Person.ConvHot (Drc)
open PersonFullUse PersonEndpointUse NoCompiler.Rel.Reorder

def leftOutputs :=
  (play LPrelude.code Drc LPrelude.cuts LPrelude.fuel LPrelude.entry [] LPrelude.tree).getD []

private theorem leftShape : leftOutputs.all (fun o =>
    (LPrelude.cuts.any fun cut => o.1.pc == some cut.1) &&
    (base o.1.mem == .mvar 0) &&
    (stores o.1.mem).all (fun p => inZone 352 p.1 p.2)) = true := by
  decide +kernel

private theorem keptPure : Person.ConvReorder.BCI.keepL.all
    (fun k => Tm.pure 32 k.1 && Tm.pure 32 k.2) = true := by
  decide +kernel

private theorem leftKeeps : leftOutputs.all (fun o =>
    Person.ConvReorder.BCI.keepL.all (fun k =>
      nf (.ld .ld o.1.mem k.1) == k.2)) = true := by
  decide +kernel

/-- Saved frame words checked against any represented original prelude result. -/
theorem left_kept_of_output {s u : State} {o : Rel.Side × Path}
    (memberOut : o ∈ leftOutputs)
    (rep : Rep (mach cLc) 1 (Gen.entryEnv (M := mach cLc) s) o.1 u) :
    Person.Conv.FastPath.Kept.KeptL s u := by
  let ρ := Gen.entryEnv (M := mach cLc) s
  have hm : u.mem = o.1.mem.M ρ := rep.2.2.2.2.1
  intro k member
  have checked := beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp leftKeeps o memberOut) k member)
  have loadEq : loadVal .ld u.mem (k.1.W ρ) = k.2.W ρ := by
    rw [hm]
    change (Tm.ld .ld o.1.mem k.1).W ρ = _
    exact (nf_W ρ _).symm.trans (congrArg (Tm.W ρ) checked)
  have pureTerms := List.all_eq_true.mp keptPure k member
  simp only [Bool.and_eq_true] at pureTerms
  let ρ₀ := Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s
  have sameRegs : ∀ i, i < 32 → ρ.w i = ρ₀.w i := fun _ _ => rfl
  have sameBase : k.1.W ρ = k.1.W ρ₀ :=
    congrArg V.W (NoCompiler.Rel.Reorder.pure_eval sameRegs _ pureTerms.1)
  have sameValue : k.2.W ρ = k.2.W ρ₀ :=
    congrArg V.W (NoCompiler.Rel.Reorder.pure_eval sameRegs _ pureTerms.2)
  rw [sameBase, sameValue] at loadEq
  have words := congrArg BitVec.toNat loadEq
  simpa only [NoCompiler.loadVal, read64, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (readLE_lt u.mem (k.1.W ρ₀) 8)] using words

/-- The exact original-image replay preserves every byte outside the
352-byte frame, including on its alternate cuts. -/
theorem left_prefix {s sf : State} {n : Nat}
    (pc : s.pc = 0x8d3e8) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) n s sf) :
    NoCompiler.Deployment.RV64.bindB Person.Program.Original.imgL cLc = true ∧
    ∃ u m, ((∃ cut ∈ LPrelude.cuts, u.pc = cut.1) ∧
      (∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem x → u.mem x = s.mem x) ∧
      Person.Conv.FastPath.Kept.KeptL s u) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) m u sf ∧ m < n := by
  refine ⟨Person.Conv.FinalImage.bindL, ?_⟩
  have rep := Gen.entrySide_rep (M := mach cLc) 1 s LPrelude.entry pc live trivial
  refine applyPlan PersonFinalMatches.left leftPlan rep link ?_ run ?_
  · intro f hf
    cases hf
  · intro o ho _ u hu
    have checked := List.all_eq_true.mp leftShape o ho
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨⟨cuts, memory⟩, writes⟩ := checked
    obtain ⟨cut, member, eq⟩ := List.any_eq_true.mp cuts
    let ρ := Gen.entryEnv (M := mach cLc) s
    have hm : u.mem = o.1.mem.M ρ := hu.2.2.2.2.1
    refine ⟨⟨cut, member, pc_of_output hu (beq_iff_eq.mp eq)⟩, ?_, ?_⟩
    · intro x outside
      rw [hm, M_of_not_stores, memory]
      · rfl
      · intro p member
        apply Nat.le_of_not_gt
        intro hit
        have checkedStore : NoCompiler.Rel.inZone 352 p.1 p.2 = true :=
          List.all_eq_true.mp writes p member
        exact outside (NoCompiler.Rel.inZone_sound ρ checkedStore hit)
    · exact left_kept_of_output ho hu

/-- Use the actual original's typed execution to transport its run to the
candidate entry's memory view. All registers, trace, exit and bytes outside
the image difference agree at the two original-code endpoints. -/
theorem original_on_candidate_data (T : Typed.TokEnv) {a}
    {s t finish : State} {Z : Word → Prop}
    (entry : Entry Drc Person.ConvHot.ec s)
    (pre : (Person.Conv.Original.Exit.σL.spec T).pre a s)
    (reads : ∀ x, ((Person.Conv.Original.Exit.σL.spec T).perm a s).readable x → ¬ Z x)
    (data : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z s t)
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s finish) :
    ∃ viewed, Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) t viewed ∧
      NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z finish viewed :=
  NoCompiler.ISA.RV64.Rel.Replacement.Congr.run_congrZ reads Person.Conv.Code.hneL run
    (Person.Conv.Original.Exit.execDone T entry pre) data

/-- Synchronize the original prelude with the original code executed over
candidate data. The run suffix needed by the reorder proof is transported
from the same cut as the concrete original proof. -/
theorem original_prefix_on_candidate_data (T : Typed.TokEnv) {a}
    {s t u finish : State} {Z : Word → Prop}
    (entry : Entry Drc Person.ConvHot.ec s)
    (pre : (Person.Conv.Original.Exit.σL.spec T).pre a s)
    (reads : ∀ x, ((Person.Conv.Original.Exit.σL.spec T).perm a s).readable x → ¬ Z x)
    (data : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z s t)
    (took : Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u)
    (tail : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) u finish) :
    ∃ v viewed, Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) t v ∧
      NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z u v ∧
      Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) v viewed ∧
      NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z finish viewed := by
  let P := (Person.Conv.Original.Exit.σL.spec T).perm a s
  let Done := (Person.Conv.Original.Exit.σL.spec T).Done a s
  have sync {x y : State}
      (steps : Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) x y) :
      Core.Exec (Step cLc P) (inDom Drc) Done x →
      ∀ z, NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z x z →
      ∃ w, Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) z w ∧
        NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z y w ∧ Core.Exec (Step cLc P) (inDom Drc) Done y := by
    induction steps with
    | refl => exact fun exec z agree => ⟨z, .refl _, agree, exec⟩
    | step inside first _ ih =>
      intro exec z agree
      cases exec with
      | done stopped => exact (stopped.1 inside).elim
      | step _ someStep next =>
        obtain ⟨_, permitted⟩ := someStep
        have exactStep := permitted.restrict first
        obtain ⟨z', zStep, matched⟩ :=
          NoCompiler.ISA.RV64.Rel.Replacement.Congr.step_congrZ reads exactStep (Person.Conv.Code.hneL _ inside) agree
        obtain ⟨w, steps, post, finish⟩ := ih (next _ exactStep) z' matched
        exact ⟨w, .step ((NoCompiler.ISA.RV64.Rel.Replacement.Congr.agz_inDom agree).mp inside)
          (zStep.mono (Machine.Perm.le_top _)) steps, post, finish⟩
  obtain ⟨v, steps, cut, exec⟩ := sync took (Person.Conv.Original.Exit.execDone T entry pre) t data
  obtain ⟨viewed, viewTail, same⟩ :=
    NoCompiler.ISA.RV64.Rel.Replacement.Congr.run_congrZ reads Person.Conv.Code.hneL tail exec cut
  exact ⟨v, viewed, steps, cut, viewTail, same⟩

private theorem replay_permissions {code : Code} {domain : Dom} {P : Perm}
    {s : State} {Done : State → Prop} (typed : Core.Exec (Step code P) (inDom domain) Done s) :
    ∀ u v, Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) s u →
      inDom domain u → NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code u v →
      ∀ i, code.instr u.pc = some i → InstrOk P i u := by
  have advance {u v : State} (run : Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) u v) :
      Core.Exec (Step code P) (inDom domain) Done u →
      Core.Exec (Step code P) (inDom domain) Done v := by
    induction run with
    | refl => exact id
    | step inside first _ ih =>
      intro exec
      cases exec with
      | done stopped => exact (stopped.1 inside).elim
      | step _ someStep next =>
        obtain ⟨_, permitted⟩ := someStep
        exact ih (next _ (permitted.restrict first))
  intro u v reached inside step i decoded
  have exec := advance reached typed
  cases exec with
  | done stopped => exact (stopped.1 inside).elim
  | step _ someStep _ =>
    obtain ⟨_, permitted⟩ := someStep
    cases permitted.restrict step with
    | exec _ fetched allowed _ =>
      have same := Option.some.inj (fetched.symm.trans decoded)
      subst i
      exact allowed
    | sys _ fetched allowed _ =>
      have same := Option.some.inj (fetched.symm.trans decoded)
      subst i
      exact allowed

/-- Data permissions for the original at every reached replay source. -/
theorem original_replay_permissions (T : Typed.TokEnv) {a} {s : State}
    (entry : Entry Drc Person.ConvHot.ec s)
    (pre : (Person.Conv.Original.Exit.σL.spec T).pre a s) :
    ∀ u v, Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u →
      inDom Drc u → NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc u v →
      ∀ i, cLc.instr u.pc = some i →
      InstrOk ((Person.Conv.Original.Exit.σL.spec T).perm a s) i u :=
  replay_permissions (Person.Conv.Original.Exit.execDone T entry pre)

/-- Data permissions for the candidate body, within its checked domain.
The patch epilogue uses its own frame and is outside this typed result. -/
theorem candidate_body_permissions (T : Typed.TokEnv) {a} {s : State}
    (entry : Entry Person.Conv.FastPath.CandidateBody.DmB 0x10e2e0 s)
    (pre : (Person.Conv.FastPath.CandidatePre.σB.spec T).pre a s) :
    ∀ u v, Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Person.Conv.FastPath.CandidateBody.DmB) s u →
      inDom Person.Conv.FastPath.CandidateBody.DmB u → NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF u v →
      ∀ i, cRcF.instr u.pc = some i →
      InstrOk ((Person.Conv.FastPath.CandidatePre.σB.spec T).perm a s) i u :=
  replay_permissions (Person.Conv.Compose.exec_of_meets (Person.Conv.FastPath.CandidateBody.meetsB T) entry pre)

private theorem jumpShape :
    ((play RJump.code Drc RJump.cuts RJump.fuel RJump.entry [] RJump.tree).getD []).all
      (fun o => (o.1.pc == some 0x10e000) && (get o.1 1 == .var 1) && (get o.1 2 == .var 2)) = true := by
  decide +kernel

private theorem patchShape :
    ((play RPatch.code Drc RPatch.cuts RPatch.fuel RPatch.entry [] RPatch.tree).getD []).all
      (fun o => (o.1.pc == some 0x10e084) ||
        ((o.1.pc == some 0x10e2e0) && (get o.1 1 == .lit 0x10e078) &&
          (get o.1 2 == nf (.rop .sub (.var 2) (.lit 96))))) = true := by
  decide +kernel

/-- Replay the candidate entry jump and guard against one counted run.
The guard's fallback and fast body entry are both represented. -/
theorem candidate_entry {s sf : State} {n : Nat}
    (pc : s.pc = 0x8d3e8) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) n s sf) :
    ∃ u m, ((u.pc = 0x10e084 ∨ (u.pc = 0x10e2e0 ∧ u.reg 1 = 0x10e078 ∧ u.reg 2 = s.reg 2 - 96)) ∧ u.exit = none) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) m u sf ∧ m < n := by
  have entryRep := Gen.entrySide_rep (M := mach cRcF) 1 s RJump.entry pc live trivial
  have jump := applyPlan (Post := fun v => v.pc = 0x10e000 ∧ v.exit = none ∧ v.reg 1 = s.reg 1 ∧ v.reg 2 = s.reg 2)
    PersonFinalMatches.jump jumpPlan entryRep link (by intro f hf; cases hf) run (by
      intro o ho vPath v hv
      have h := List.all_eq_true.mp jumpShape o ho
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ra := hv.2.2.1 1 (by decide)
      have sp := hv.2.2.1 2 (by decide)
      rw [h.1.2] at ra
      rw [h.2] at sp
      exact ⟨pc_of_output hv h.1.1, hv.2.1, ra, sp⟩)
  obtain ⟨v, k, ⟨vPc, vLive, vLink, vSP⟩, jumpSteps, tail, shorter⟩ := jump
  have patchRep := Gen.entrySide_rep (M := mach cRcF) 1 v RPatch.entry vPc vLive trivial
  have patchLink : (mach cRcF).retOk ((Gen.entryEnv (M := mach cRcF) v).w 1) := by
    change aligned (v.reg 1) 4
    rw [vLink]
    exact link
  have patch := applyPlan (Post := fun u => (u.pc = 0x10e084 ∨ (u.pc = 0x10e2e0 ∧ u.reg 1 = 0x10e078 ∧ u.reg 2 = s.reg 2 - 96)) ∧ u.exit = none)
    PersonFinalMatches.patch patchPlan patchRep patchLink
    (by intro f hf; cases hf) tail (by
      intro o ho uPath u hu
      have h := List.all_eq_true.mp patchShape o ho
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨?_, hu.2.1⟩
      rcases h with fallback | ⟨⟨fast, linkTerm⟩, spTerm⟩
      · exact .inl (pc_of_output hu fallback)
      · have ra := hu.2.2.1 1 (by decide)
        rw [linkTerm] at ra
        have sp := hu.2.2.1 2 (by decide)
        rw [spTerm, nf_W] at sp
        change u.reg 2 = v.reg 2 - 96 at sp
        exact .inr ⟨pc_of_output hu fast, ra, sp.trans (congrArg (· - 96) vSP)⟩)
  obtain ⟨u, m, post, patchSteps, rest, lt⟩ := patch
  exact ⟨u, m, post, jumpSteps.trans patchSteps, rest, Nat.lt_trans lt shorter⟩

/-- The checked true-guard path delivers the existing body signature,
including the adjusted stack arguments and preserved capabilities. -/
theorem candidate_typed_body (T : Typed.TokEnv) {ι : Logic.Val} {F : Typed.TokFp} {s : State}
    (entry : Entry Person.ConvGuard.DI Person.ConvGuard.eI s)
    (hyp : Person.ConvGuard.Hyp s) (guard : Person.ConvGuard.Guard s)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (lo : 2384 ≤ (s.reg Reg.sp).toNat) (hi : (s.reg Reg.sp).toNat ≤ 2 ^ 60) :
    ∃ u, Core.Run (Step Person.ConvGuard.codeI Perm.top) (inDom Person.ConvGuard.DI) s u ∧
      Person.ConvGuard.EndFacts s u ∧
      Person.Conv.FastPath.CandidatePre.σB.Pre T (Person.Conv.FastPath.CandidatePre.shift ι) F u := by
  obtain ⟨u, run, facts⟩ := Person.ConvGuard.patch_end entry.pc entry.live entry.ret
    entry.retAligned (Person.Conv.FastPath.CandidateExit.runPre hyp guard entry.sp entry.retAligned)
  obtain ⟨d8, d, od, od2⟩ := Person.Conv.FastPath.CandidatePre.guard_iota T pre guard
  exact ⟨u, run_iff_core.mp run, facts,
    Person.Conv.FastPath.CandidatePre.pre_body T pre layout lo hi d8 d od od2 facts.sp facts.args facts.frame
      (fun k hk => by rw [show u.reg Reg.sp = _ from facts.sp]; exact facts.stackArgs k hk)⟩

private theorem setupShape :
    ((play RSetup.code Drc RSetup.cuts RSetup.fuel RSetup.entry [] RSetup.tree).getD []).all
      (fun o => (o.1.pc == some 0x10e31c) && (get o.1 1 == .var 1) &&
        (get o.1 2 == nf (.rop .sub (.var 2) (.lit 2288)))) = true := by decide +kernel

/-- The exact candidate body setup reaches the entry consumed by MapSpec. -/
theorem candidate_setup {s sf : State} {n : Nat}
    (pc : s.pc = 0x10e2e0) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) n s sf) :
    ∃ u m, (u.pc = 0x10e31c ∧ u.exit = none ∧ u.reg 1 = s.reg 1 ∧ u.reg 2 = s.reg 2 - 2288) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) m u sf ∧ m < n := by
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s RSetup.entry pc live trivial
  refine applyPlan PersonFinalMatches.setup setupPlan rep link ?_ run ?_
  · intro f hf
    cases hf
  · intro o ho _ u hu
    have check := List.all_eq_true.mp setupShape o ho
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    have ra := hu.2.2.1 1 (by decide)
    have sp := hu.2.2.1 2 (by decide)
    rw [check.1.2] at ra
    rw [check.2, nf_W] at sp
    exact ⟨pc_of_output hu check.1.1, hu.2.1, ra, sp⟩

private def packEnv (t : State) : Env :=
  { Gen.entryEnv (M := Person.Conv.FastPath.Prelude.InitialMap.IM) t with
    w := fun i => match i with
      | 32 => 0 | 33 => t.reg 2 | 34 => t.reg 16 | 35 => t.reg 26 | 36 => t.reg 1
      | 37 => t.reg 9 | 38 => t.reg 18 | 39 => t.reg 19 | 40 => t.reg 20
      | 41 => t.reg 21 | 42 => t.reg 22 | 43 => t.reg 23 | 44 => t.reg 24
      | 45 => t.reg 25 | 46 => t.reg 27
      | _ => (Gen.entryEnv (M := Person.Conv.FastPath.Prelude.InitialMap.IM) t).w i
    m := fun _ => t.mem }

private def packRegs : List (Reg × Tm) :=
  [(2, .var 33), (10, .rop .add (.rop .add (.var 33) (.lit 136)) (.rop .mul (.lit 8) (.var 32))),
   (11, .rop .sub (.var 35) (.var 32)), (26, .var 35), (12, .rop .add (.var 34) (.var 32)),
   (16, .var 34), (1, .var 36), (9, .var 37), (18, .var 38), (19, .var 39),
   (20, .var 40), (21, .var 41), (22, .var 42), (23, .var 43), (24, .var 44),
   (25, .var 45), (27, .var 46)]

private def packFacts : List Tm :=
  [.br .bltu (.var 32) (.var 35), .bnot (.br .bltu (.lit 256) (.var 35)),
   .br .bltu (.var 33) (.lit 0x1000000000000000),
   .ite (.bnot (.br .bltu (.var 33) (.rop .add (.var 34) (.rop .mul (.lit 2) (.var 35)))))
     (.blit true) (.bnot (.br .bltu (.var 34) (.rop .add (.var 33) (.lit 2384)))),
   .bnot (.br .bltu (.rop .sub (.rop .add (.var 34) (.rop .mul (.lit 2) (.var 35))) (.lit 1)) (.var 34))]

set_option maxRecDepth 12000 in
/-- Initialize the real pack-loop invariant from the concrete setup
registers and filter bounds. At iteration zero the map memory relation
uses the current memory directly. -/
theorem map_entry_at_pack_head {t : State}
    (pc : t.pc = 0x10e3f0) (live : t.exit = none)
    (buffer : t.reg 10 = t.reg 2 + 136)
    (count : t.reg 11 = t.reg 26) (filter : t.reg 12 = t.reg 16)
    (positive : (0 : Word) < t.reg 26) (bound : t.reg 26 ≤ 256)
    (stack : t.reg 2 < 0x1000000000000000)
    (side : t.reg 16 + 2 * t.reg 26 ≤ t.reg 2 ∨ t.reg 2 + 2384 ≤ t.reg 16)
    (noWrap : t.reg 16 ≤ t.reg 16 + 2 * t.reg 26 - 1)
    (link : aligned (t.reg 1) 4) :
    ∃ ρ, Person.Conv.FastPath.Prelude.InitialMap.MapEntry ρ t := by
  let ρ := packEnv t
  have ret : Person.Conv.FastPath.Prelude.InitialMap.IM.retOk (ρ.w 1) := link
  have regs : ∀ q ∈ packRegs, Person.Conv.FastPath.Prelude.InitialMap.IM.reg t q.1.val = q.2.W ρ := by
    intro q h
    simp only [packRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst q <;> try rfl
    · change t.reg 10 = t.reg 2 + 136 + 8 * 0
      simpa using buffer
    · change t.reg 11 = t.reg 26 - 0
      simpa using count
    · change t.reg 12 = t.reg 16 + 0
      simpa using filter
  have facts : ∀ f ∈ packFacts, f.B ρ = true := by
    intro f h
    simp only [packFacts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;> subst f
    · exact decide_eq_true positive
    · change (!decide ((256 : Word) < t.reg 26)) = true
      simpa using bound
    · exact decide_eq_true stack
    · change (orT (.bnot (.br .bltu (.var 33) (.rop .add (.var 34) (.rop .mul (.lit 2) (.var 35)))))
        (.bnot (.br .bltu (.var 34) (.rop .add (.var 33) (.lit 2384))))).B ρ = true
      rw [orT_B, Bool.or_eq_true]
      rcases side with below | above
      · left
        change (!decide (t.reg 2 < t.reg 16 + 2 * t.reg 26)) = true
        simpa using below
      · right
        change (!decide (t.reg 16 < t.reg 2 + 2384)) = true
        simpa using above
    · change (!decide (t.reg 16 + 2 * t.reg 26 - 1 < t.reg 16)) = true
      simpa using noWrap
  have cut : CutHolds (M := Person.Conv.FastPath.Prelude.InitialMap.IM) Person.Conv.FastPath.Prelude.InitialMap.II.ra
      Person.Conv.FastPath.Prelude.InitialMap.J.C ρ (ρ.w Person.Conv.FastPath.Prelude.InitialMap.II.ra) t t :=
    ⟨pc, pc, live, live, trivial, trivial, regs, regs, rfl, rfl, facts⟩
  have inv : Person.Conv.FastPath.Prelude.InitialMap.J.Inv Person.Conv.FastPath.Prelude.InitialMap.IM Person.Conv.FastPath.Prelude.InitialMap.II ρ.w ρ 0 t :=
    ⟨ρ, cut, ret, rfl, (fun _ _ => rfl), rfl, (fun _ _ => rfl),
      (fun _ _ => rfl), (fun _ h => (BitVec.not_lt_zero h).elim)⟩
  refine ⟨ρ, rfl, inv, ?_⟩
  change (0 : Word) < t.reg 26 - 0
  simpa using positive

theorem ready_at_pack_head {t : State}
    (pc : t.pc = 0x10e3f0) (live : t.exit = none)
    (buffer : t.reg 10 = t.reg 2 + 136)
    (count : t.reg 11 = t.reg 26) (filter : t.reg 12 = t.reg 16)
    (positive : (0 : Word) < t.reg 26) (bound : t.reg 26 ≤ 256)
    (stack : t.reg 2 < 0x1000000000000000)
    (side : t.reg 16 + 2 * t.reg 26 ≤ t.reg 2 ∨ t.reg 2 + 2384 ≤ t.reg 16)
    (noWrap : t.reg 16 ≤ t.reg 16 + 2 * t.reg 26 - 1)
    (height : Person.Conv.FastPath.Prelude.InitialMap.HasHeight (t.reg 2) t.mem)
    (link : aligned (t.reg 1) 4)
    (pairZero : loadVal .ld t.mem (t.reg 2 + 88) = 0#64) :
    ∃ ρ, Person.Conv.FastPath.Prelude.InitialMap.Ready ρ t := by
  obtain ⟨ρ, entry⟩ := map_entry_at_pack_head pc live buffer count filter
    positive bound stack side noWrap link
  exact ⟨ρ, entry, height, link, pairZero⟩

private def unsignedWordLoad : Tm → Bool
  | .ld .lwu _ _ => true
  | _ => false

private theorem unsignedWordLoad_value {ρ : Env} {term : Tm}
    (checked : unsignedWordLoad term = true) :
    ∃ x : BitVec 32, term.W ρ = x.setWidth 64 := by
  cases term <;> simp only [unsignedWordLoad, Bool.false_eq_true] at checked
  case ld op m a =>
    cases op <;> simp only [unsignedWordLoad, Bool.false_eq_true] at checked
    case lwu =>
      exact ⟨_, Person.ConvGuard.lwu_eq _ _⟩

private theorem packStartPins : Person.Conv.FastPath.Prelude.InitialMap.bodyOuts.all (fun o =>
    if o.1.pc == some 0x10e3f0 then
      (get o.1 10 == nf (.rop .add (get o.1 2) (.lit 136))) &&
      (get o.1 12 == get o.1 16) && (get o.1 1 == .var 1) &&
      (o.2.lookup (nf (.br .blt (.lit 0) (get o.1 26))) == some true) &&
      (get o.1 26 == nf (.rwop .addw (get o.1 11) (.lit 0))) &&
      unsignedWordLoad (get o.1 11) && (get o.1 2 == .var 2)
    else true) = true := by decide +kernel

private def packPairSlot (o : Rel.Side) : Tm :=
  .ld .ld o.mem (.rop .add (.var 2) (.lit 88))

private theorem packPairZero : Person.Conv.FastPath.Prelude.InitialMap.bodyOuts.all (fun o =>
    if o.1.pc == some 0x10e3f0 then nf (packPairSlot o.1) == .lit 0 else true) = true := by
  decide +kernel

/-- The remaining placement, size and saved-height facts at the
reachable packing endpoint. -/
def PackBounds (s : State) : Prop :=
  ∀ o ∈ Person.Conv.FastPath.Prelude.InitialMap.bodyOuts, o.1.pc = some 0x10e3f0 →
    o.2.Holds (Gen.entryEnv (M := Person.Conv.FastPath.Prelude.InitialMap.IM) s) →
    ∀ t, Rep Person.Conv.FastPath.Prelude.InitialMap.IM 1 (Gen.entryEnv (M := Person.Conv.FastPath.Prelude.InitialMap.IM) s) o.1 t →
      t.reg 26 ≤ 256 ∧
      (t.reg 16 + 2 * t.reg 26 ≤ t.reg 2 ∨ t.reg 2 + 2384 ≤ t.reg 16) ∧
      t.reg 16 ≤ t.reg 16 + 2 * t.reg 26 - 1 ∧
      Person.Conv.FastPath.Prelude.InitialMap.HasHeight (t.reg 2) t.mem

/-- The body replay checks the initial pack destination, counter, source
and link. The remaining bounds supply the checked MapSpec invariant. -/
theorem body_layout_of_pack_bounds {s : State}
    (entryLink : aligned (s.reg 1) 4) (entrySP : s.reg 2 < 0x1000000000000000)
    (bounds : PackBounds s) :
    Person.Conv.FastPath.Prelude.InitialMap.BodyLayout s := by
  intro o member pc path t rep
  have pins := List.all_eq_true.mp packStartPins o member
  simp only [pc, beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq] at pins
  obtain ⟨⟨⟨⟨⟨⟨bufferTerm, filterTerm⟩, linkTerm⟩, positiveTerm⟩, depthTerm⟩, unsignedTerm⟩, spTerm⟩ := pins
  let ρ := Gen.entryEnv (M := Person.Conv.FastPath.Prelude.InitialMap.IM) s
  have regs (r : Nat) (hr : r < 32) : Rel.regN t r = (get o.1 r).W ρ := rep.2.2.1 r hr
  have buffer : t.reg 10 = t.reg 2 + 136 := by
    change Rel.regN t 10 = Rel.regN t 2 + 136
    rw [regs 10 (by decide), regs 2 (by decide), bufferTerm, nf_W]
    rfl
  have filter : t.reg 12 = t.reg 16 := by
    change Rel.regN t 12 = Rel.regN t 16
    rw [regs 12 (by decide), regs 16 (by decide), filterTerm]
  have link : aligned (t.reg 1) 4 := by
    have h := regs 1 (by decide)
    rw [linkTerm] at h
    change t.reg 1 = s.reg 1 at h
    exact h.symm ▸ entryLink
  have signed := lookup_sound ρ o.2 _ true positiveTerm path
  rw [nf_B] at signed
  change (0#64).slt ((get o.1 26).W ρ) = true at signed
  rw [← regs 26 (by decide)] at signed
  have posInt := BitVec.slt_iff_toInt_lt.mp signed
  change 0 < (t.reg 26).toInt at posInt
  have positive : (0 : Word) < t.reg 26 := by
    rw [BitVec.toInt_eq_toNat_of_lt (BitVec.toInt_pos_iff.mp (Int.le_of_lt posInt))] at posInt
    apply BitVec.lt_def.mpr
    change 0 < (t.reg 26).toNat
    omega
  obtain ⟨x, xEq⟩ := unsignedWordLoad_value (ρ := ρ) unsignedTerm
  have count11 : t.reg 11 = x.setWidth 64 := (regs 11 (by decide)).trans xEq
  have count26 : t.reg 26 = x.signExtend 64 := by
    have h := regs 26 (by decide)
    rw [depthTerm, nf_W] at h
    change t.reg 26 = evalRW .addw ((get o.1 11).W ρ) 0 at h
    rw [xEq] at h
    simpa [evalRW, w32] using h
  have xPos : 0 < x.toInt := by
    rw [count26, BitVec.toInt_signExtend_of_le (by decide)] at posInt
    exact posInt
  have msb : x.msb = false := by
    cases h : x.msb
    · rfl
    · exact (Int.not_lt_of_ge (Int.le_of_lt xPos) (BitVec.toInt_neg_of_msb_true h)).elim
  have count : t.reg 11 = t.reg 26 :=
    count11.trans ((BitVec.signExtend_eq_setWidth_of_msb_false msb).symm.trans count26.symm)
  have sp := regs 2 (by decide)
  rw [spTerm] at sp
  change t.reg 2 = s.reg 2 at sp
  have high : t.reg 2 < 0x1000000000000000 := sp.symm ▸ entrySP
  obtain ⟨small, side, nowrap, height⟩ := bounds o member pc path t rep
  have zero := List.all_eq_true.mp packPairZero o member
  simp only [pc, beq_self_eq_true, ite_true, beq_iff_eq] at zero
  have pair : loadVal .ld t.mem (t.reg 2 + 88) = 0#64 := by
    rw [sp, show t.mem = o.1.mem.M ρ from rep.2.2.2.2.1]
    exact (nf_W ρ _).symm.trans (congrArg (Tm.W ρ) zero)
  exact ready_at_pack_head (pc_of_output rep pc) rep.2.1 buffer count filter
    positive small high side nowrap height link pair

/-- Separately framed prefixes carry entry agreement to their heads. This
also applies to prefixes from distinct loaded ELF states. -/
theorem agree_after_heads {s t u v : State} {ZL ZR Z : Word → Prop}
    (entry : ∀ x, ¬ Z x → s.mem x = t.mem x)
    (left : ∀ x, ¬ ZL x → u.mem x = s.mem x)
    (right : ∀ x, ¬ ZR x → v.mem x = t.mem x)
    (leftIn : ∀ x, ZL x → Z x) (rightIn : ∀ x, ZR x → Z x) :
    ∀ x, ¬ Z x → u.mem x = v.mem x := by
  intro x hx
  exact (left x (fun h => hx (leftIn x h))).trans
    ((entry x hx).trans (right x (fun h => hx (rightIn x h))).symm)

#print axioms left_prefix
#print axioms original_on_candidate_data
#print axioms original_prefix_on_candidate_data
#print axioms original_replay_permissions
#print axioms candidate_body_permissions
#print axioms candidate_entry
#print axioms candidate_setup
#print axioms ready_at_pack_head
#print axioms body_layout_of_pack_bounds
#print axioms candidate_typed_body
#print axioms agree_after_heads
end Person.Conv.FastPath.Prelude.Heads
