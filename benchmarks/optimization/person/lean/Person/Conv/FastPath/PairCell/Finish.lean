import Person.Conv.FastPath.Right.Check
import Person.Conv.Arithmetic.Finish
import Person.Conv.FastPath.Compare
import Lean.Elab.Tactic.BVDecide

/-! Interpret the checked candidate bytes with the shared requant finish.
The inputs are the lane and parameter words at the current cut. -/

namespace Person.Conv.FastPath.PairCell.Finish
open Person.Fast

open NoCompiler NoCompiler.Rel

private theorem min_swap (a b : Word) : evalR .min a b = evalR .min b a := by
  simp only [evalR]
  bv_decide

def pairOperand (ρ : Env) (lane k : Nat) : Word :=
  loadVal .lw (ρ.m 1) (ρ.w k + 8#64 * ρ.w 39 + BitVec.ofNat 64 (4 * lane))

def pairLaneWord (ρ : Env) (lane : Nat) : Word :=
  let low := (ρ.w 1048576 <<< 40).sshiftRight 40
  if lane = 0 then low else evalRW .addw ((ρ.w 1048576 - low) >>> 24) 0

theorem laneWord_eq (ρ : Env) (e : Fin 2) :
    pairLaneWord ρ e.val = (Person.Conv.FastPath.Compare.lane (ρ.w 1048576) e.val).signExtend 64 := by
  have bound := e.isLt
  rcases (show e.val = 0 ∨ e.val = 1 by omega) with he | he
  · rw [he]
    simp only [pairLaneWord, ite_true, Person.Conv.FastPath.Compare.lane]
    generalize ρ.w 1048576 = packed
    bv_decide
  · rw [he]
    simp only [pairLaneWord, show ¬ (1 : Nat) = 0 from by decide, ite_false,
      Person.Conv.FastPath.Compare.lane, evalRW, w32]
    generalize ρ.w 1048576 = packed
    bv_decide

def pairFinishEnv (ρ : Env) (lane : Nat) : Env :=
  { ρ with w := fun i => match i with
    | 200 => pairLaneWord ρ lane
    | 201 => pairOperand ρ lane 11
    | 202 => pairOperand ρ lane 12
    | 203 => pairOperand ρ lane 17
    | i => ρ.w i }

private theorem bias_odd (a b : Word) :
    evalRW .addw (evalRW .addw a b) 0#64 = evalRW .addw a (evalRW .addw b 0#64) := by
  simp only [evalRW, w32]
  bv_decide

private theorem radd (a b : Word) : evalR .add a b = a + b := rfl
private theorem rmul (a b : Word) : evalR .mul a b = a * b := rfl
private theorem rsub (a b : Word) : evalR .sub a b = a - b := rfl

theorem even (ρ : Env) :
    Person.Generated.Replay.Right.replayValues[0].W ρ = finTU.W (pairFinishEnv ρ 0) := by
  simp only [Person.Generated.Replay.Right.replayValues, List.getElem_cons_zero, finTU, Tm.W, Tm.eval, V.W, V.B, V.M,
    pairFinishEnv, pairLaneWord, pairOperand, evalSh, evalBr, ite_true, radd, rmul,
    Nat.reduceMul, BitVec.add_zero]
  by_cases h : ρ.w 17 = 0#64 <;> simp [h, min_swap]

theorem odd (ρ : Env) :
    Person.Generated.Replay.Right.replayValues[1].W ρ = finTU.W (pairFinishEnv ρ 1) := by
  simp only [Person.Generated.Replay.Right.replayValues, List.getElem_cons_succ, List.getElem_cons_zero,
    finTU, Tm.W, Tm.eval, V.W, V.B, V.M, pairFinishEnv, pairLaneWord, pairOperand, evalSh, evalBr,
    Nat.reduceMul, radd, rmul, rsub]
  by_cases h : ρ.w 17 = 0#64 <;> simp [h, min_swap]
  congr 5
  exact bias_odd _ _

end Person.Conv.FastPath.PairCell.Finish
