import Person.Conv.FastPath.Prelude.Heads
import Person.Generated.Replay.Certificate
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Identify the original loop's rank directly from the accepted ELF
replay at 0x8d69c. Alternative cuts remain explicit. -/
namespace Person.Fast.LeftRankZero
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Conv.FinalImage (cLc)
open Person.ConvHot (Drc)

private def slotTerm (o : Rel.Side) (off : Word) : Tm :=
  nf (.ld .ld o.mem (nf (.rop .add (get o 2) (.lit off))))

private theorem checked : Heads.leftOutputs.all (fun o =>
    if o.1.pc == some 0x8d69c then
      (get o.1 9 == .lit 0) &&
      (slotTerm o.1 112 == .lit 0) && (slotTerm o.1 144 == .lit 0) &&
      (slotTerm o.1 152 == .lit 0)
    else true) = true := by
  decide +kernel

theorem rank_of_output {s t : State} {o : Rel.Side × Path}
    (member : o ∈ Heads.leftOutputs) (pc : o.1.pc = some 0x8d69c)
    (rep : Gen.Rep (mach cLc) 1 (Gen.entryEnv (M := mach cLc) s) o.1 t)
    (w : Nat → Word) :
    Person.Generated.Replay.Certificate.replayCert.R.left.rank.eval (Rel.regN t) t.mem w = 0 := by
  have facts := List.all_eq_true.mp checked o member
  simp only [pc, beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq] at facts
  obtain ⟨⟨⟨counter, batch⟩, row⟩, column⟩ := facts
  let ρ := Gen.entryEnv (M := mach cLc) s
  have sp : Rel.regN t 2 = (get o.1 2).W ρ := rep.2.2.1 2 (by decide)
  have mem : t.mem = o.1.mem.M ρ := rep.2.2.2.2.1
  have r9 : Rel.regN t 9 = 0 := by
    have h : Rel.regN t 9 = (get o.1 9).W ρ := rep.2.2.1 9 (by decide)
    rw [h, counter]
    rfl
  have zeroSlot (offset : Word) (h : slotTerm o.1 offset = .lit 0) :
      loadVal .ld t.mem (Rel.regN t 2 + offset) = 0 := by
    have value := congrArg (Tm.W ρ) h
    unfold slotTerm at value
    rw [nf_W] at value
    change loadVal .ld (o.1.mem.M ρ) ((nf (.rop .add (get o.1 2) (.lit offset))).W ρ) = 0 at value
    rw [nf_W] at value
    rw [mem, sp]
    exact value
  change ((loadVal .ld t.mem (Rel.regN t 2 + 112) *
      loadVal .ld t.mem (Rel.regN t 2 + 40) + loadVal .ld t.mem (Rel.regN t 2 + 144)) *
      loadVal .ld t.mem (Rel.regN t 2 + 64) + loadVal .ld t.mem (Rel.regN t 2 + 152)) *
      loadVal .ld t.mem (Rel.regN t 2 + 128) + Rel.regN t 9 = 0
  rw [zeroSlot 112 batch, zeroSlot 144 row, zeroSlot 152 column, r9]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem concreteCuts : Heads.leftOutputs.all (fun o =>
    LPrelude.cuts.any (fun cut => o.1.pc == some cut.1)) = true := by decide +kernel

/-- Every represented successful endpoint of the accepted left replay
has rank zero, without constructing a second symbolic exploration. -/
theorem prefix_rank {s sf : State} {n : Nat}
    (pc : s.pc = 0x8d3e8) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) n s sf) :
    ∃ u m, ((∃ cut ∈ LPrelude.cuts, u.pc = cut.1) ∧
      (u.pc = 0x8d69c →
        ∀ w : Nat → Word, Person.Generated.Replay.Certificate.replayCert.R.left.rank.eval (Rel.regN u) u.mem w = 0)) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) m u sf ∧ m < n := by
  have rep := Gen.entrySide_rep (M := mach cLc) 1 s LPrelude.entry pc live trivial
  refine applyPlan PersonFinalMatches.left leftPlan rep link ?_ run ?_
  · intro f hf
    cases hf
  · intro o member _ u hu
    obtain ⟨cut, inCuts, symbolic⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp concreteCuts o member)
    have atCut := pc_of_output hu (beq_iff_eq.mp symbolic)
    refine ⟨⟨cut, inCuts, atCut⟩, ?_⟩
    intro atHead w
    have equal : cut.1 = 0x8d69c := atCut.symm.trans atHead
    exact rank_of_output member ((beq_iff_eq.mp symbolic).trans (congrArg some equal)) hu w

#print axioms rank_of_output
#print axioms prefix_rank
end Person.Fast.LeftRankZero
