import Person.Fast.RightCellReplay

namespace Person.Fast.RightCellReplay.Advance

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open PersonFullUse PersonEndpointUse
open Person.Conv.FinalImage (cRcF)

set_option maxRecDepth 60000
set_option maxHeartbeats 1200000

private def exhausted : Tm :=
  .br .beq (.rop .add (.var 20) (.lit 0xffffffffffffffff)) (.lit 0)

private theorem endpointChecks : outcomes.all (fun o =>
    (o.1.pc == some 0x10e4a4 && o.2.contains (exhausted, false)) ||
    (o.1.pc == some 0x10e3b4 && o.2.contains (exhausted, true))) = true := by
  decide +kernel

/-- At a checked advance endpoint, the actual countdown is zero exactly
on the edge into the pair-boundary code. -/
theorem endpoint_of_countdown {o : Side × Path} (member : o ∈ outcomes)
    {ρ : Env} (path : o.2.Holds ρ) {count : Word}
    (test : exhausted.B ρ = (count == 0#64)) :
    (o.1.pc = some 0x10e4a4 ∧ count ≠ 0#64) ∨
      (o.1.pc = some 0x10e3b4 ∧ count = 0#64) := by
  have route := List.all_eq_true.mp endpointChecks o member
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at route
  rcases route with ⟨pc, taken⟩ | ⟨pc, taken⟩
  · have branch : exhausted.B ρ = false := path (exhausted, false) taken
    exact Or.inl ⟨pc, beq_eq_false_iff_ne.mp (test.symm.trans branch)⟩
  · have branch : exhausted.B ρ = true := path (exhausted, true) taken
    exact Or.inr ⟨pc, beq_iff_eq.mp (test.symm.trans branch)⟩

end Person.Fast.RightCellReplay.Advance
