import Person.Fast.CheckL
import Person.Fast.CoreLU
import Person.ConvFinal
import Person.ConvCert
import Person.Nest.PinLDef

/-! # L's checks for its summary

The checks `Reorder.sum_of_checked_values` reads, of L's checked spec (`certSpec`, the reorder
block's left side with the replay's tables) at the original's code: the side check, the visit
check, the out values (`replayValues`), the sum jump's pins, and the requant contract. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Person.Fast.L
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

abbrev dX := decN certSpec.decX
theorem dX_sound : DecSound dX := decN_sound certSpec.decX_sound

theorem checkC : certSpec.check Lowered.isa dX replayCode Person.ConvHot.Drc = true := by
  native_decide
theorem visitC : certSpec.visitOk Lowered.isa dX Person.ConvCert.replayCert.R.out
    Person.ConvCert.replayCert.R.len Person.ConvCert.replayCert.R.lim = true := by
  native_decide
theorem valuesC : certSpec.valOk Lowered.isa dX replayValues replayCode Person.ConvHot.Drc = true := by
  native_decide
theorem values_eq : replayValues = [Person.Fast.vLU] := by native_decide

/-- Every end has one jump, L's sum loop, with the pins `tgL` (as `ConvNest.pinsWith`). -/
def pinsC : Bool :=
  (certSpec.endsJ Lowered.isa dX replayCode Person.ConvHot.Drc).all fun e =>
    e.2.2.length == 1 && e.2.2.all fun r => match r.1 with
      | .sum J => J.pinOk dX r.2.2 e.2.1 Person.ConvNest.tgL && J.memOk r.2.2 2384 1 && r.2.1 == 0 &&
          J.g == Person.ConvNest.gL && J.N == .var 36 && J.k == 32 && J.a == 33 && J.w32
      | .map _ => false
theorem pinsC_ok : pinsC = true := by native_decide

theorem ccsC : certSpec.ccs = [Person.RqContract.callL] := by native_decide
theorem callsC : CallsOk (Lowered.machU Person.Fast.uq) Lowered.isa.ra
    (certSpec.cfg Lowered.isa replayCode Person.ConvHot.Drc) := by
  intro C hC
  change C ∈ certSpec.ccs at hC
  rw [ccsC, List.mem_singleton] at hC
  subst hC
  exact Person.ConvFinal.callL

end Person.Fast.L
