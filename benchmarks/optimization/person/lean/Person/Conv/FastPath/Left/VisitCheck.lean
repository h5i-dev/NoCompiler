import Person.Conv.FastPath.Reorder.LevelDecision
import Person.Conv.FastPath.Compare
import Person.Conv.FastPath.Summary
import NoCompiler.Rel.Reorder.Summary
import Person.Conv.FastPath.Block
import Person.Conv.Code
import NoCompiler.Rel.Symbolic.Decision.Table.Basic
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! L's visit check (`visitOk`): the nonlinear queries come from a table proved by hand. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

abbrev SL : Spec := { Person.ConvReorder.BCI.R.left with hints := Person.ConvReorder.RC.hints }
abbrev oT := Person.ConvReorder.RC.out
abbrev lT := Person.ConvReorder.RC.len
abbrev limT := Person.ConvReorder.RC.lim
def P0L : Path := factsPath SL.C.facts
def csL : List Tm := SL.cells.map (SL.sT Person.Conv.FastPath.Reorder.LevelDecision.decV)
def rAL : Tm := SL.sT Person.Conv.FastPath.Reorder.LevelDecision.decV SL.rank
def pfL : List Tm := SL.C.facts.filter (Tm.pure limT)
def P2L : Path := factsPath pfL ++ factsPath (pfL.map (Tm.shift limT)) ++ [(eqT rAL (Tm.shift limT rAL), false)]

def tabL : List (Path × Tm × Bool) :=
  csL.map (fun c => (P0L, norm (NLemma.ltT (.rop .sub c oT) lT), true)) ++
  csL.map (fun c => (P0L, norm (NLemma.leT (.lit (BitVec.ofNat 64 (SL.zone + SL.zoneHi)))
      (.rop .sub c (.rop .sub (.var NoCompiler.ISA.RV64.Rel.Lowered.isa.sp) (.lit (BitVec.ofNat 64 SL.zone))))), true)) ++
  [(P0L, norm (eqT (.rop .mul (SL.sT Person.Conv.FastPath.Reorder.LevelDecision.decV SL.N) (.lit (BitVec.ofNat 64 SL.cells.length))) lT), true)] ++
  csL.flatMap (fun a => csL.map fun b => (P2L, norm (eqT a (Tm.shift limT b)), false))

theorem hvL_tab : SL.visitOk NoCompiler.ISA.RV64.Rel.Lowered.isa (decTab tabL Person.Conv.FastPath.Reorder.LevelDecision.decV) oT lT limT = true := by
  native_decide

-- the concrete terms the hand proofs read
theorem csL_eq : csL = [.rop .add (.rop .add (.var 29) (.rop .mul (.rop .add (.rop .mul (.rop .add
    (.rop .mul (.var 32) (.var 3)) (.var 33)) (.var 4)) (.var 34)) (.var 30))) (.var 35)] := by native_decide
theorem NL_eq : SL.sT Person.Conv.FastPath.Reorder.LevelDecision.decV SL.N = .rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30) := by native_decide
theorem lT_eq : lT = .rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30) := by native_decide
theorem oT_eq : oT = .var 29 := by native_decide
theorem zL : SL.zone = 0 ∧ SL.zoneHi = 2384 ∧ SL.cells.length = 1 ∧ limT = 64 := by native_decide
theorem rAL_eq : rAL = .rop .add (.rop .mul (.rop .add (.rop .mul (.rop .add
    (.rop .mul (.var 32) (.var 3)) (.var 33)) (.var 4)) (.var 34)) (.var 30)) (.var 35) := by native_decide
theorem factsL : [(.br .beq (.var 32) (.lit 0x0#64) : Tm), .br .bltu (.var 33) (.var 3), .br .bltu (.var 34) (.var 4),
    .br .bltu (.var 35) (.var 30)].all (· ∈ SL.C.facts) = true := by native_decide

end Person.ConvNest
