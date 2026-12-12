import Person.Conv.FastPath.Left.Check
import Person.Conv.FastPath.PairCell.Frame
import Person.Conv.FastPath.LoadDecision
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Value checking on the left's existing explored ends. The value decider
can use the output/stack frame without changing symbolic exploration. -/

namespace Person.Fast.PairCellLeft

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Conv.FastPath.Left.Check (certSpec)
open Person.Generated.Replay.Left (replayCode replayValues)
open Person.Conv.FastPath.PairCell.Frame (rows rows_sound shapeRows shapeRows_sound rankRows rankRows_sound)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev segmentDec := decN certSpec.decX
abbrev valueDec := decTabSub rows segmentDec

theorem valueDec_sound : DecSound valueDec :=
  decTabSub_sound rows_sound (decN_sound certSpec.decX_sound)

private abbrev cutDec := decTabSub (shapeRows ++ rankRows ++ rows) segmentDec

abbrev checkedSegmentDec := Person.Conv.FastPath.LoadDecision.decS cutDec cutDec

theorem checkedSegmentDec_sound : DecSound checkedSegmentDec := by
  have tables : TabOk (shapeRows ++ rankRows ++ rows) := by
    intro e h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact shapeRows_sound e h
      · exact rankRows_sound e h
    · exact rows_sound e h
  have h := decTabSub_sound tables (decN_sound certSpec.decX_sound)
  exact Person.Conv.FastPath.LoadDecision.decS_sound h h

/-- The transition and value checks inspect the same checked endpoints.
Compute the symbolic paths once. -/
private def endsChecked : Bool :=
  certSpec.pre NoCompiler.ISA.RV64.Rel.Lowered.isa &&
    match certSpec.runs NoCompiler.ISA.RV64.Rel.Lowered.isa checkedSegmentDec replayCode Person.ConvHot.Drc with
    | some outs =>
      (outs.all (certSpec.endOk NoCompiler.ISA.RV64.Rel.Lowered.isa checkedSegmentDec)) &&
        certSpec.valAt valueDec replayValues outs
    | none => false

private theorem ends_checked : endsChecked = true := by
  native_decide

private theorem checked_parts :
    certSpec.check NoCompiler.ISA.RV64.Rel.Lowered.isa checkedSegmentDec replayCode Person.ConvHot.Drc = true ∧
      certSpec.valAt valueDec replayValues
        (certSpec.endsJ NoCompiler.ISA.RV64.Rel.Lowered.isa checkedSegmentDec replayCode Person.ConvHot.Drc) = true := by
  have combined := ends_checked
  unfold endsChecked at combined
  obtain ⟨pre, ends⟩ := Bool.and_eq_true_iff.mp combined
  cases run : certSpec.runs NoCompiler.ISA.RV64.Rel.Lowered.isa checkedSegmentDec replayCode Person.ConvHot.Drc with
  | none => simp [run] at ends
  | some outs =>
    rw [run] at ends
    obtain ⟨checked, values⟩ := Bool.and_eq_true_iff.mp ends
    constructor
    · simp only [Spec.check, pre, run, Bool.true_and]
      exact checked
    · simpa only [Spec.endsJ, run, Option.getD_some] using values

theorem check : certSpec.check NoCompiler.ISA.RV64.Rel.Lowered.isa checkedSegmentDec replayCode Person.ConvHot.Drc = true :=
  checked_parts.1

theorem checked_values :
    certSpec.valAt valueDec replayValues
      (certSpec.endsJ NoCompiler.ISA.RV64.Rel.Lowered.isa checkedSegmentDec replayCode Person.ConvHot.Drc) = true :=
  checked_parts.2

end Person.Fast.PairCellLeft
