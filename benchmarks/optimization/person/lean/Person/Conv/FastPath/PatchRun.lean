import Person.Conv.Guard.ImageCode
import Person.Conv.Guard.Basic
open NoCompiler.ISA.RV64.Rel

/-! # The patch with the guard true, at the image's addresses: it runs to the body's call

`nc_conv_patch` and `nc_conv_guard` (`codeI` over `DI`) from the patch's entry, every pointer
aligned and the guard's result nonzero, leave `DI` only at `nc_conv_body`'s entry (0x10e2e0). -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

/-- The run's certificate: the guard's facts, its result nonzero, the alignment; the one exit is
    the body's entry. -/
def runTrI : Cert :=
  { certAlI with pre := hypT ++ [alignedT, .bnot okZeroT, spAlT, raAlT] ++ ptrAlT,
                 exits := [0x10e2e0#64] }

theorem runs_TrI : runsWith (decArithWith (refutesT runTrI.table runTrI.search)) codeI DI eI runTrI =
    true := by native_decide

end Person.ConvGuard

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

/-- The run's decision procedure and its exploration's ends. -/
abbrev decTr := decArithWith (refutesT runTrI.table runTrI.search)
def patchOuts : Option (List (NoCompiler.Rel.Side × Path)) :=
  Gen.exploreP NoCompiler.ISA.RV64.Rel.Lowered.isa NoCompiler.ISA.RV64.Rel.Lowered.need (cfgRun (decLem runTrI.lemmas decTr) runTrI codeI DI) runTrI.fuel []
    (entrySide eI) (factsPath runTrI.pre)

/-- Every end is the body's call: pc 0x10e2e0, `ra` the patch's return point, `sp` 96 below the
    entry's, `a0`–`a6` the entry's. -/
def endOk (o : NoCompiler.Rel.Side × Path) : Bool :=
  o.1.pc == some 0x10e2e0#64 && Gen.get o.1 1 == .lit 0x10e078#64 &&
    Gen.get o.1 2 == .rop .add (.var 2) (.lit (0#64 - 96#64)) &&
    (List.range 7).all fun i => Gen.get o.1 (10 + i) == .var (10 + i)

end Person.ConvGuard
