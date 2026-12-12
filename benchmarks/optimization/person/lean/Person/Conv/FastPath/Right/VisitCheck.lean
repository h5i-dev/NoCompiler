import Person.Conv.FastPath.Reorder.LevelDecision
import Person.Conv.FastPath.Compare
import Person.Conv.FastPath.Summary
import NoCompiler.Rel.Reorder.Summary
import Person.Conv.FastPath.Block
import Person.Conv.Code
import NoCompiler.Rel.Symbolic.Decision.Table.Basic
import Person.Conv.FastPath.Left.VisitCheck
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! R's visit check (`visitOk`): the nonlinear queries come from a table proved by hand. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

abbrev SR : Spec := { Person.ConvReorder.BCI.R.right with hints := Person.ConvReorder.RC.hints }



def P0R : Path := factsPath SR.C.facts
def csR : List Tm := SR.cells.map (SR.sT Person.Conv.FastPath.Reorder.LevelDecision.decV)
def rAR : Tm := SR.sT Person.Conv.FastPath.Reorder.LevelDecision.decV SR.rank
def pfR : List Tm := SR.C.facts.filter (Tm.pure limT)
def P2R : Path := factsPath pfR ++ factsPath (pfR.map (Tm.shift limT)) ++ [(eqT rAR (Tm.shift limT rAR), false)]

def tabR : List (Path × Tm × Bool) :=
  csR.map (fun c => (P0R, norm (NLemma.ltT (.rop .sub c oT) lT), true)) ++
  csR.map (fun c => (P0R, norm (NLemma.leT (.lit (BitVec.ofNat 64 (SR.zone + SR.zoneHi)))
      (.rop .sub c (.rop .sub (.var NoCompiler.ISA.RV64.Rel.Lowered.isa.sp) (.lit (BitVec.ofNat 64 SR.zone))))), true)) ++
  [(P0R, norm (eqT (.rop .mul (SR.sT Person.Conv.FastPath.Reorder.LevelDecision.decV SR.N) (.lit (BitVec.ofNat 64 SR.cells.length))) lT), true)] ++
  [(P0R, norm (NLemma.leT (SR.sT Person.Conv.FastPath.Reorder.LevelDecision.decV SR.N) (.lit (BitVec.ofNat 64 ((2 ^ 64 - 1) / SR.cells.length)))), true)] ++
  csR.flatMap (fun a => csR.map fun b => (P2R, norm (eqT a (Tm.shift limT b)), false))

end Person.ConvNest
