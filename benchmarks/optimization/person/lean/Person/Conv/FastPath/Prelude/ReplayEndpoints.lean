import Person.Conv.FastPath.Prelude.ReplayJump
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

set_option maxHeartbeats 2500000

namespace Person.Fast

namespace PersonEndpointUse
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open Person.Conv.FinalImage Person.ConvHot PersonFullUse

/-- A concrete-PC postcondition can use the Lean-computed set of checked endpoints. -/
theorem pc_of_output {full : Code} {s u : State} {o : Side × Path}
    (rep : Rep (mach full) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (Gen.entryEnv (M := mach full) s) o.1 u)
    {pc : Word} (h : o.1.pc = some pc) :
    u.pc = pc := by
  have hp := rep.1
  rw [h] at hp
  exact hp

private theorem jumpOutputs :
    ((play RJump.code Drc RJump.cuts RJump.fuel RJump.entry [] RJump.tree).getD []).all
      (fun o => o.1.pc == some 0x10e000) = true := by decide +kernel

/-- Replay the entry jump against the complete candidate run. -/
theorem jumpToPatch {s sf : State} {n : Nat}
    (rep : Rep (mach cRcF) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (Gen.entryEnv (M := mach cRcF) s)
      (entrySide RJump.entry) s)
    (ra : (mach cRcF).retOk ((Gen.entryEnv (M := mach cRcF) s).w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra))
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) n s sf) :
    ∃ u m, u.pc = 0x10e000 ∧ Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) m u sf ∧ m < n := by
  refine applyPlan PersonFinalMatches.jump jumpPlan rep ra ?_ run ?_
  · intro f hf
    cases hf
  · intro o ho _ u hr
    exact pc_of_output hr (beq_iff_eq.mp (List.all_eq_true.mp jumpOutputs o ho))

private theorem postOutputs :
    ((play RPostMapGuarded.code Drc RPostMapGuarded.cuts RPostMapGuarded.fuel
      RPostMapGuarded.entry RPostMapGuarded.seed RPostMapGuarded.tree).getD []).all
      (fun o => o.1.pc == some 0x10e4a4) = true := by decide +kernel

/-- The real post-repack suffix reaches the candidate rank-zero head, consuming
    a positive number of steps of the original full-code run. -/
theorem postMapToRankZero {s sf : State} {n : Nat}
    (rep : Rep (mach cRcF) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (Gen.entryEnv (M := mach cRcF) s)
      (entrySide RPostMapGuarded.entry) s)
    (ra : (mach cRcF).retOk ((Gen.entryEnv (M := mach cRcF) s).w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra))
    (facts : RPostMapGuarded.seed.Holds (Gen.entryEnv (M := mach cRcF) s))
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) n s sf) :
    ∃ u m, u.pc = 0x10e4a4 ∧ Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) m u sf ∧ m < n := by
  refine applyPlan PersonFinalMatches.post commitPlan rep ra facts run ?_
  intro o ho _ u hr
  have h := beq_iff_eq.mp (List.all_eq_true.mp postOutputs o ho)
  exact pc_of_output hr h

private theorem leftOutputs :
    ((play LPrelude.code Drc LPrelude.cuts LPrelude.fuel
      LPrelude.entry LPrelude.seed LPrelude.tree).getD []).all
      (fun o => LPrelude.cuts.any fun cut => o.1.pc == some cut.1) = true :=
  by decide +kernel

theorem leftToCut {s sf : State} {n : Nat}
    (rep : Rep (mach cLc) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (Gen.entryEnv (M := mach cLc) s)
      (entrySide LPrelude.entry) s)
    (ra : (mach cLc).retOk ((Gen.entryEnv (M := mach cLc) s).w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra))
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) n s sf) :
    ∃ u m, (∃ cut ∈ LPrelude.cuts, u.pc = cut.1) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) m u sf ∧ m < n := by
  refine applyPlan PersonFinalMatches.left leftPlan rep ra ?_ run ?_
  · intro f hf
    cases hf
  · intro o ho _ u hr
    obtain ⟨cut, hc, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp leftOutputs o ho)
    exact ⟨cut, hc, pc_of_output hr (beq_iff_eq.mp he)⟩

#print axioms jumpToPatch
#print axioms postMapToRankZero
#print axioms leftToCut
end PersonEndpointUse

end Person.Fast
