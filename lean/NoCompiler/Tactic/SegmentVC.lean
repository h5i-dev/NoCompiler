import Lean
import NoCompiler.ISA.RV64.Rel.Composition.Segment.VC
import NoCompiler.Rel.Symbolic.HandGoal

namespace NoCompiler.Rel.VC
open Lean Meta Elab Tactic
open NoCompiler.ISA.RV64.Rel

deriving instance ToExpr for ROp
deriving instance ToExpr for RWOp
deriving instance ToExpr for UOp
deriving instance ToExpr for ShOp
deriving instance ToExpr for ShWOp
deriving instance ToExpr for LdOp
deriving instance ToExpr for BrOp
deriving instance ToExpr for Tm
deriving instance ToExpr for SegmentObservation

private partial def listItems (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return []
  if e.isAppOfArity ``List.cons 3 then
    return e.getAppArgs[1]! :: (← listItems e.getAppArgs[2]!)
  throwError "expected a computed list, got {e}"

private def introFacts (source prefixName : String) (n : Nat) : TacticM (Array Ident) := do
  let src := mkIdent (.mkSimple source)
  let mut names := #[]
  for i in [:n] do
    let name := mkIdent (.mkSimple (prefixName ++ toString i))
    evalTactic (← `(tactic| have $name := ($src).1))
    evalTactic (← `(tactic| replace $src := ($src).2))
    names := names.push name
  evalTactic (← `(tactic| clear $src))
  return names

private def present (goal : MVarId) (out : Expr) : TacticM (List MVarId) := do
  setGoals [goal]
  let names := (#["u", "pc", "live", "trace", "mem", "frame", "regs", "branches"]).map
    (fun n => mkIdent (.mkSimple n))
  evalTactic (← `(tactic| intro $names*))
  let registers ← introFacts "regs" "r" (← listItems out.getAppArgs[1]!).length
  let branches ← introFacts "branches" "b" (← listItems out.getAppArgs[3]!).length
  let frame := mkIdent `frame
  let hs := #[mkIdent `pc, mkIdent `mem, frame] ++ registers ++ branches
  evalTactic (← `(tactic| dsimp only [BranchFact, endpointWrites, evalFootprint, SegmentObservation.mem, stores, base,
    List.map, Prod.fst, Prod.snd, Tm.W_var, Tm.W_lit, Tm.W_rop, Tm.W_rwop, Tm.W_uop,
    Tm.W_sh, Tm.W_shw, Tm.W_ld, Tm.W_b2w, Tm.B_br, Tm.B_bnot, Tm.B_blit, Tm.M_st, Tm.M_mvar,
    entryEnv, regN, Env.w, Env.m,
    evalR, evalRW, evalU, evalSh, evalShW, evalBr, loadVal] at $hs*))
  evalTactic (← `(tactic| try simp only [Nat.reduceLT, dite_eq_left, dite_eq_right,
    GoalBv.sll_amt, GoalBv.srl_amt, GoalBv.sra_amt] at $hs*))
  getGoals

private def splitVCs (goal : MVarId) (outs : List Expr) : TacticM (List MVarId) := do
  match outs with
  | [] => goal.assign (mkConst ``True.intro); return []
  | out :: tail =>
    let [one, rest] ← goal.apply (mkConst ``And.intro)
      | throwError "could not split segment obligations"
    let goals ← present one out
    return goals ++ (← splitVCs rest tail)

/-- Compute the actual certified path projections. Each path gets a Lean goal
    with exit state `u`, `pc`, `live`, `trace`, `mem`, and `frame`. Register
    facts `r0`, `r1`, … follow the requested register order. Branch facts
    `b0`, `b1`, … follow the explorer's path order (last branch first). -/
syntax (name := segmentVcs) "segment_vcs" : tactic

@[tactic segmentVcs] unsafe def evalSegmentVcs : Tactic := fun _ => withMainContext do
  profileitM Exception "segment VC generation" (← getOptions) do
    let goal ← getMainGoal
    let ty := (← instantiateMVars (← goal.getType)).headBeta.consumeMData
    unless ty.isAppOfArity ``SegmentVC 4 do throwError "expected a SegmentVC goal"
    let args := ty.getAppArgs
    let mapped ← mkAppM ``List.map #[mkApp (mkConst ``SegmentObservation.project) args[0]!, args[1]!]
    if mapped.hasFVar || mapped.hasMVar then
      throwError "segment code, entry, and requested register list must be closed"
    -- Evaluation only chooses a candidate; the equality is certified in the kernel.
    let values ← evalExpr (List SegmentObservation) (toTypeExpr (List SegmentObservation)) mapped
    let reduced := toExpr values
    let outs ← listItems reduced
    let rule := mkAppN (mkConst ``SegmentVC.of_eq) (args ++ #[reduced])
    let [checked, target] ← goal.apply rule
      | throwError "could not instantiate the certified VC rule"
    setGoals [checked]
    evalTactic (← `(tactic| rfl))
    setGoals (← splitVCs target outs)

end NoCompiler.Rel.VC
