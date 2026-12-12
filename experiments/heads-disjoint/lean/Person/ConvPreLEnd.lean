import Person.ConvPreLChk
import Person.Conv.FastPath.LoadDecision
import NoCompiler.Rel.Symbolic.Arithmetic.WExactP
open NoCompiler.ISA.RV64.Rel

/-! # L's prelude check, by obligation: its one explored end (the oc head) and the head cut. -/
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

/-- The prelude's decision: `decV` with the block's and the prelude's lemma hints, loads resolved
    through stores (`decS`), the path's equalities and exact 32-bit operations (`decWxP`). -/
def decP := decLem (RC.hints ++ XL.hints)
  (Person.Conv.FastPath.LoadDecision.decS (decWxP Person.Conv.FastPath.Reorder.LevelDecision.decV) (decWxP Person.Conv.FastPath.Reorder.LevelDecision.decV))

def preLRuns := preLB.runs NoCompiler.ISA.RV64.Rel.Lowered.isa decP Person.Conv.Code.cLc Person.Generated.HotPatch.Elf.Drc
def preLE : Rel.Side × Path × List JRec :=
  match preLRuns with
  | some (e :: _) => e
  | _ => (⟨none, fun _ => .lit 0, .mvar 0⟩, [], [])
def headCE : Cut := BCI.R.left.headC0
def thE := pin headCE [] preLE.1 preLE.1
def muE := headCE.memories preLE.1 preLE.1

end Person.ConvReorder
