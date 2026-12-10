import Person.Fast.CheckL
import Person.Fast.PairCellFrame
import Person.Nest.DecS

/-! Value checking on the left's existing explored ends. The value decider
can use the output/stack frame without changing symbolic exploration. -/

namespace Person.Fast.PairCellLeft

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast.L (certSpec replayCode replayValues)
open Person.Fast.PairCellFrame (rows rows_sound shapeRows shapeRows_sound rankRows rankRows_sound)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

abbrev segmentDec := decN certSpec.decX
abbrev valueDec := decTabSub rows segmentDec

theorem valueDec_sound : DecSound valueDec :=
  decTabSub_sound rows_sound (decN_sound certSpec.decX_sound)

theorem values :
    certSpec.valAt valueDec replayValues
      (certSpec.endsJ Lowered.isa segmentDec replayCode Person.ConvHot.Drc) = true := by
  native_decide

private abbrev cutDec := decTabSub (shapeRows ++ rankRows ++ rows) segmentDec

abbrev checkedSegmentDec := Person.NestDec.decS cutDec cutDec

theorem checkedSegmentDec_sound : DecSound checkedSegmentDec := by
  have tables : TabOk (shapeRows ++ rankRows ++ rows) := by
    intro e h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact shapeRows_sound e h
      · exact rankRows_sound e h
    · exact rows_sound e h
  have h := decTabSub_sound tables (decN_sound certSpec.decX_sound)
  exact Person.NestDec.decS_sound h h

theorem check : certSpec.check Lowered.isa checkedSegmentDec replayCode Person.ConvHot.Drc = true := by
  native_decide

theorem checked_values :
    certSpec.valAt valueDec replayValues
      (certSpec.endsJ Lowered.isa checkedSegmentDec replayCode Person.ConvHot.Drc) = true := by
  native_decide

end Person.Fast.PairCellLeft
