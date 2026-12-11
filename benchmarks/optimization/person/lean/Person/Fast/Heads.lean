import Person.Fast.ReplayEndpoints
import Person.Fast.InitialMap
import Person.Fast.PreludeFrame
import Person.ConvE2E
import Person.ConvOrigExit
import Person.ConvCandExit

/-! Exact-image convolution prelude endpoints and their frame agreement. -/
set_option maxHeartbeats 2500000

namespace Person.Fast.Heads
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Gen
open Person.ConvFinal (cLc cRcF)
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

/-- The exact original-image replay preserves every byte outside the
352-byte frame, including on its alternate cuts. -/
theorem left_prefix {s sf : State} {n : Nat}
    (pc : s.pc = 0x8d3e8) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (ReplaceCtxRV64.stepOf cLc) (inDom Drc) n s sf) :
    ReplaceMixed.bindB Person.Orig.imgL cLc = true ∧
    ∃ u m, ((∃ cut ∈ LPrelude.cuts, u.pc = cut.1) ∧
      (∀ x, ¬ (NoCompiler.Spec.stackRegion s 352).mem x → u.mem x = s.mem x) ∧
      Person.ConvE2E.KeptL s u) ∧
      Core.Steps (ReplaceCtxRV64.stepOf cLc) (inDom Drc) s u ∧
      Core.Run.N (ReplaceCtxRV64.stepOf cLc) (inDom Drc) m u sf ∧ m < n := by
  refine ⟨Person.ConvFinal.bindL, ?_⟩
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
    · intro k member
      have checked := beq_iff_eq.mp (List.all_eq_true.mp
        (List.all_eq_true.mp leftKeeps o ho) k member)
      have loadEq : loadVal .ld u.mem (k.1.W ρ) = k.2.W ρ := by
        rw [hm]
        change (Tm.ld .ld o.1.mem k.1).W ρ = _
        exact (nf_W ρ _).symm.trans (congrArg (Tm.W ρ) checked)
      have pureTerms := List.all_eq_true.mp keptPure k member
      simp only [Bool.and_eq_true] at pureTerms
      let ρ₀ := Gen.entryEnv (M := Lowered.mach) s
      have sameRegs : ∀ i, i < 32 → ρ.w i = ρ₀.w i := fun _ _ => rfl
      have sameBase : k.1.W ρ = k.1.W ρ₀ :=
        congrArg V.W (NoCompiler.Rel.Reorder.pure_eval sameRegs _ pureTerms.1)
      have sameValue : k.2.W ρ = k.2.W ρ₀ :=
        congrArg V.W (NoCompiler.Rel.Reorder.pure_eval sameRegs _ pureTerms.2)
      rw [sameBase, sameValue] at loadEq
      have words := congrArg BitVec.toNat loadEq
      simpa only [NoCompiler.loadVal, read64, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (readLE_lt u.mem (k.1.W ρ₀) 8)] using words

/-- Use the actual original's typed execution to transport its run to the
candidate entry's memory view. All registers, trace, exit and bytes outside
the image difference agree at the two original-code endpoints. -/
theorem original_on_candidate_data (T : Typed.TokEnv) {a}
    {s t finish : State} {Z : Word → Prop}
    (entry : Entry Drc Person.ConvHot.ec s)
    (pre : (Person.ConvOrigExit.σL.spec T).pre a s)
    (reads : ∀ x, ((Person.ConvOrigExit.σL.spec T).perm a s).readable x → ¬ Z x)
    (data : ReplaceCongrRV64.AgZ Z s t)
    (run : Core.Run (ReplaceCtxRV64.stepOf cLc) (inDom Drc) s finish) :
    ∃ viewed, Core.Run (ReplaceCtxRV64.stepOf cLc) (inDom Drc) t viewed ∧
      ReplaceCongrRV64.AgZ Z finish viewed :=
  ReplaceCongrRV64.run_congrZ reads Person.ConvCodes.hneL run
    (Person.ConvOrigExit.execDone T entry pre) data

/-- Synchronize the original prelude with the original code executed over
candidate data. The run suffix needed by the reorder proof is transported
from the same cut as the concrete original proof. -/
theorem original_prefix_on_candidate_data (T : Typed.TokEnv) {a}
    {s t u finish : State} {Z : Word → Prop}
    (entry : Entry Drc Person.ConvHot.ec s)
    (pre : (Person.ConvOrigExit.σL.spec T).pre a s)
    (reads : ∀ x, ((Person.ConvOrigExit.σL.spec T).perm a s).readable x → ¬ Z x)
    (data : ReplaceCongrRV64.AgZ Z s t)
    (took : Core.Steps (ReplaceCtxRV64.stepOf cLc) (inDom Drc) s u)
    (tail : Core.Run (ReplaceCtxRV64.stepOf cLc) (inDom Drc) u finish) :
    ∃ v viewed, Core.Steps (ReplaceCtxRV64.stepOf cLc) (inDom Drc) t v ∧
      ReplaceCongrRV64.AgZ Z u v ∧
      Core.Run (ReplaceCtxRV64.stepOf cLc) (inDom Drc) v viewed ∧
      ReplaceCongrRV64.AgZ Z finish viewed := by
  let P := (Person.ConvOrigExit.σL.spec T).perm a s
  let Done := (Person.ConvOrigExit.σL.spec T).Done a s
  have sync {x y : State}
      (steps : Core.Steps (ReplaceCtxRV64.stepOf cLc) (inDom Drc) x y) :
      Core.Exec (Step cLc P) (inDom Drc) Done x →
      ∀ z, ReplaceCongrRV64.AgZ Z x z →
      ∃ w, Core.Steps (ReplaceCtxRV64.stepOf cLc) (inDom Drc) z w ∧
        ReplaceCongrRV64.AgZ Z y w ∧ Core.Exec (Step cLc P) (inDom Drc) Done y := by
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
          ReplaceCongrRV64.step_congrZ reads exactStep (Person.ConvCodes.hneL _ inside) agree
        obtain ⟨w, steps, post, finish⟩ := ih (next _ exactStep) z' matched
        exact ⟨w, .step ((ReplaceCongrRV64.agz_inDom agree).mp inside)
          (zStep.mono (Shared.Perm.le_top _)) steps, post, finish⟩
  obtain ⟨v, steps, cut, exec⟩ := sync took (Person.ConvOrigExit.execDone T entry pre) t data
  obtain ⟨viewed, viewTail, same⟩ :=
    ReplaceCongrRV64.run_congrZ reads Person.ConvCodes.hneL tail exec cut
  exact ⟨v, viewed, steps, cut, viewTail, same⟩

private theorem replay_permissions {code : Code} {domain : Dom} {P : Perm}
    {s : State} {Done : State → Prop} (typed : Core.Exec (Step code P) (inDom domain) Done s) :
    ∀ u v, Core.Steps (ReplaceCtxRV64.stepOf code) (inDom domain) s u →
      inDom domain u → ReplaceCtxRV64.stepOf code u v →
      ∀ i, code.instr u.pc = some i → InstrOk P i u := by
  have advance {u v : State} (run : Core.Steps (ReplaceCtxRV64.stepOf code) (inDom domain) u v) :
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
    (pre : (Person.ConvOrigExit.σL.spec T).pre a s) :
    ∀ u v, Core.Steps (ReplaceCtxRV64.stepOf cLc) (inDom Drc) s u →
      inDom Drc u → ReplaceCtxRV64.stepOf cLc u v →
      ∀ i, cLc.instr u.pc = some i →
      InstrOk ((Person.ConvOrigExit.σL.spec T).perm a s) i u :=
  replay_permissions (Person.ConvOrigExit.execDone T entry pre)

/-- Data permissions for the candidate body, within its checked domain.
The patch epilogue uses its own frame and is outside this typed result. -/
theorem candidate_body_permissions (T : Typed.TokEnv) {a} {s : State}
    (entry : Entry Person.ConvCandBody.DmB 0x10e2e0 s)
    (pre : (Person.ConvCandPre.σB.spec T).pre a s) :
    ∀ u v, Core.Steps (ReplaceCtxRV64.stepOf cRcF) (inDom Person.ConvCandBody.DmB) s u →
      inDom Person.ConvCandBody.DmB u → ReplaceCtxRV64.stepOf cRcF u v →
      ∀ i, cRcF.instr u.pc = some i →
      InstrOk ((Person.ConvCandPre.σB.spec T).perm a s) i u :=
  replay_permissions (Person.ConvCompose.exec_of_meets (Person.ConvCandBody.meetsB T) entry pre)

private theorem jumpShape :
    ((play RJump.code Drc RJump.cuts RJump.fuel RJump.entry [] RJump.tree).getD []).all
      (fun o => (o.1.pc == some 0x10e000) && (get o.1 1 == .var 1)) = true := by
  decide +kernel

private theorem patchShape :
    ((play RPatch.code Drc RPatch.cuts RPatch.fuel RPatch.entry [] RPatch.tree).getD []).all
      (fun o => (o.1.pc == some 0x10e084) ||
        ((o.1.pc == some 0x10e2e0) && (get o.1 1 == .lit 0x10e078))) = true := by
  decide +kernel

/-- Replay the candidate entry jump and guard against one counted run.
The guard's fallback and fast body entry are both represented. -/
theorem candidate_entry {s sf : State} {n : Nat}
    (pc : s.pc = 0x8d3e8) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (ReplaceCtxRV64.stepOf cRcF) (inDom Drc) n s sf) :
    ∃ u m, ((u.pc = 0x10e084 ∨ (u.pc = 0x10e2e0 ∧ u.reg 1 = 0x10e078)) ∧ u.exit = none) ∧
      Core.Steps (ReplaceCtxRV64.stepOf cRcF) (inDom Drc) s u ∧
      Core.Run.N (ReplaceCtxRV64.stepOf cRcF) (inDom Drc) m u sf ∧ m < n := by
  have entryRep := Gen.entrySide_rep (M := mach cRcF) 1 s RJump.entry pc live trivial
  have jump := applyPlan (Post := fun v => v.pc = 0x10e000 ∧ v.exit = none ∧ v.reg 1 = s.reg 1)
    PersonFinalMatches.jump jumpPlan entryRep link (by intro f hf; cases hf) run (by
      intro o ho vPath v hv
      have h := List.all_eq_true.mp jumpShape o ho
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ra := hv.2.2.1 1 (by decide)
      rw [h.2] at ra
      exact ⟨pc_of_output hv h.1, hv.2.1, ra⟩)
  obtain ⟨v, k, ⟨vPc, vLive, vLink⟩, jumpSteps, tail, shorter⟩ := jump
  have patchRep := Gen.entrySide_rep (M := mach cRcF) 1 v RPatch.entry vPc vLive trivial
  have patchLink : (mach cRcF).retOk ((Gen.entryEnv (M := mach cRcF) v).w 1) := by
    change aligned (v.reg 1) 4
    rw [vLink]
    exact link
  have patch := applyPlan (Post := fun u => (u.pc = 0x10e084 ∨ (u.pc = 0x10e2e0 ∧ u.reg 1 = 0x10e078)) ∧ u.exit = none)
    PersonFinalMatches.patch patchPlan patchRep patchLink
    (by intro f hf; cases hf) tail (by
      intro o ho uPath u hu
      have h := List.all_eq_true.mp patchShape o ho
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨?_, hu.2.1⟩
      rcases h with fallback | ⟨fast, linkTerm⟩
      · exact .inl (pc_of_output hu fallback)
      · have ra := hu.2.2.1 1 (by decide)
        rw [linkTerm] at ra
        exact .inr ⟨pc_of_output hu fast, ra⟩)
  obtain ⟨u, m, post, patchSteps, rest, lt⟩ := patch
  exact ⟨u, m, post, jumpSteps.trans patchSteps, rest, Nat.lt_trans lt shorter⟩

/-- The checked true-guard path delivers the existing body signature,
including the adjusted stack arguments and preserved capabilities. -/
theorem candidate_typed_body (T : Typed.TokEnv) {ι : Typed.Val} {F : Typed.TokFp} {s : State}
    (entry : Entry Person.ConvGuard.DI Person.ConvGuard.eI s)
    (hyp : Person.ConvGuard.Hyp s) (guard : Person.ConvGuard.Guard s)
    (pre : Person.ConvCandPre.σL.Pre T ι F s)
    (layout : ∀ c ∈ Person.ConvCandPre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (Spec.stackRegion s 2384).mem x)
    (lo : 2384 ≤ (s.reg Reg.sp).toNat) (hi : (s.reg Reg.sp).toNat ≤ 2 ^ 60) :
    ∃ u, Core.Run (Step Person.ConvGuard.codeI Perm.top) (inDom Person.ConvGuard.DI) s u ∧
      Person.ConvGuard.EndFacts s u ∧
      Person.ConvCandPre.σB.Pre T (Person.ConvCandPre.shift ι) F u := by
  obtain ⟨u, run, facts⟩ := Person.ConvGuard.patch_end entry.pc entry.live entry.ret
    entry.retAligned (Person.ConvCandExit.runPre hyp guard entry.sp entry.retAligned)
  obtain ⟨d8, d, od, od2⟩ := Person.ConvCandPre.guard_iota T pre guard
  exact ⟨u, run_iff_core.mp run, facts,
    Person.ConvCandPre.pre_body T pre layout lo hi d8 d od od2 facts.sp facts.args facts.frame
      (fun k hk => by rw [show u.reg Reg.sp = _ from facts.sp]; exact facts.stackArgs k hk)⟩

private theorem setupShape :
    ((play RSetup.code Drc RSetup.cuts RSetup.fuel RSetup.entry [] RSetup.tree).getD []).all
      (fun o => (o.1.pc == some 0x10e31c) && (get o.1 1 == .var 1)) = true := by decide +kernel

/-- The exact candidate body setup reaches the entry consumed by MapSpec. -/
theorem candidate_setup {s sf : State} {n : Nat}
    (pc : s.pc = 0x10e2e0) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (ReplaceCtxRV64.stepOf cRcF) (inDom Drc) n s sf) :
    ∃ u m, (u.pc = 0x10e31c ∧ u.exit = none ∧ u.reg 1 = s.reg 1) ∧
      Core.Steps (ReplaceCtxRV64.stepOf cRcF) (inDom Drc) s u ∧
      Core.Run.N (ReplaceCtxRV64.stepOf cRcF) (inDom Drc) m u sf ∧ m < n := by
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s RSetup.entry pc live trivial
  refine applyPlan PersonFinalMatches.setup setupPlan rep link ?_ run ?_
  · intro f hf
    cases hf
  · intro o ho _ u hu
    have check := List.all_eq_true.mp setupShape o ho
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    have ra := hu.2.2.1 1 (by decide)
    rw [check.2] at ra
    exact ⟨pc_of_output hu check.1, hu.2.1, ra⟩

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
#print axioms candidate_typed_body
#print axioms agree_after_heads
end Person.Fast.Heads
