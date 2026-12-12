import NoCompiler.Typed.Semantics.Capability
import NoCompiler.Typed.Semantics.Signature
import NoCompiler.ISA.RV64.Typed.Sem
import NoCompiler.Logic.Integer.Search

open NoCompiler.Logic

namespace NoCompiler.ISA.RV64.Typed
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

/-- Check whether the right signature's entry conditions follow from the left
    with the same valuation and footprints. -/
def _root_.NoCompiler.Typed.Sig.entryWeaker (left right : Sig) : Bool :=
  right.inRegs.all (left.inRegs.contains ·) && right.entryCaps == left.entryCaps &&
    decide (right.stack ≤ left.stack) && Query.decide ⟨[left.pre], right.pre⟩

end NoCompiler.ISA.RV64.Typed
