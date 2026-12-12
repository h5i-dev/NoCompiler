import Person.Internal.LeftLoopObligations
import NoCompiler.Rel.Summary.JumpValues
import Person.Conv.FastPath.Left.Accumulator

/-! `pinsL`: every explored end of L's loop has one jump, L's sum loop at depth 0, whose head
values are `tgL` (counter and accumulator 0, bound `D`, input offset 128, input row
`IN + (y·W + x)·D`, filter row `FL + oc·D`) and whose memory is the head's with stores into the
frame only. Its run is `PinL`. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

def pinsWith (dc : Path → Tm → Option Bool) : Bool :=
  (SL.endsJ NoCompiler.ISA.RV64.Rel.Lowered.isa dc Person.Conv.Code.cLc Person.Generated.HotPatch.Elf.Drc).all fun e =>
    e.2.2.length == 1 && e.2.2.all fun r => match r.1 with
      | .sum J => J.pinOk dc r.2.2 e.2.1 tgL && J.memOk r.2.2 2384 1 && r.2.1 == 0 &&
          J.g == gL && J.N == .var 36 && J.k == 32 && J.a == 33 && J.w32
      | .map _ => false

def pinsL : Bool := pinsWith dL

end Person.ConvNest
