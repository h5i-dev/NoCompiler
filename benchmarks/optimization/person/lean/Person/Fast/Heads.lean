import Person.Fast.ReplayEndpoints
import Person.Fast.InitialMap
import Person.Fast.PreludeFrame
import Person.ConvE2E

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
#print axioms candidate_setup
#print axioms agree_after_heads
end Person.Fast.Heads
