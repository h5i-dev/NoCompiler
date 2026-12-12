import Lean
import NoCompiler.Rel.Symbolic.TermTable
import NoCompiler.Rel.Symbolic.Exec

/-!
Packed generated data, expanded during elaboration: `unpack% e` evaluates `e` (data read through a
`Pool`, e.g. `pool.tabN ids`) when the definition is elaborated and stands for the value as a
literal term, the same term the literal file (terms in full) has. A checker that reads the
definition therefore sees literal data: the pool, its tables and their decoding are not part of
what it evaluates. The source stays packed (each term written once); the file reader is the
elaborator, as for `deployment_elf`, and nothing about the expansion is trusted beyond that: the
definitions are their literal values, whatever produced them.

Two shapes of the literal files are not plain constructor terms: a symbolic side's registers
(`fun r => (#[…] : Array Tm)[r]?.getD (.var r)`) and a call entry's path, normalised when read
(`(… : Path).map normLit`). The data writes them as `SideLit` and `NormPath`, which the expansion
turns into those terms.
-/

namespace NoCompiler.Rel.Unpack
open Lean Elab Term Meta

deriving instance ToExpr for ROp
deriving instance ToExpr for RWOp
deriving instance ToExpr for UOp
deriving instance ToExpr for ShOp
deriving instance ToExpr for ShWOp
deriving instance ToExpr for LdOp
deriving instance ToExpr for BrOp
deriving instance ToExpr for Tm
deriving instance ToExpr for NLemma
deriving instance ToExpr for Hint
deriving instance ToExpr for Logic.CStep

/-- A symbolic side as the literal files write it: its registers as an array (`.var r` past
    it), as `Pool.side` reads them. -/
structure SideLit where
  pc : Option Word
  regs : Array Tm
  mem : Tm
  deriving ToExpr

/-- A path the literal files normalise when it is read (`List.map normLit`). -/
structure NormPath where
  path : Path
  deriving ToExpr

/-- The side `Pool.side pc regs mem` is, with its registers' terms. -/
def _root_.NoCompiler.Rel.Pool.sideLit (p : Pool) (pc : Option Word) (regs : Array Nat)
    (mem : Nat) : SideLit :=
  { pc, regs := regs.map p.tm, mem := p.tm mem }

/-- `t` with the `SideLit` and `NormPath` placeholders replaced by the literal files' terms. -/
def literal (t : Expr) : TermElabM Expr := do
  let regsOf ← elabTerm (← `(fun (a : Array Tm) (r : Nat) => a[r]?.getD (.var r))) none
  let normOf ← elabTerm (← `(fun (p : Path) => p.map normLit)) none
  let side ← elabTerm (← `(Side.mk)) none
  let pathT ← elabTerm (← `(Path)) none
  let regsOf ← instantiateMVars regsOf
  let normOf ← instantiateMVars normOf
  let side ← instantiateMVars side
  let pathT ← instantiateMVars pathT
  return t.replace fun e =>
    match e.getAppFn, e.getAppNumArgs with
    | .const ``SideLit.mk _, 3 =>
      let a := e.getAppArgs
      some (mkApp3 side a[0]! (regsOf.beta #[a[1]!]) a[2]!)
    | .const ``NormPath.mk _, 1 => some (normOf.beta #[e.appArg!])
    | .const ``SideLit _, 0 => some (mkConst ``Side)
    | .const ``NormPath _, 0 => some pathT
    | _, _ => none

/-- `unpack% e`: the value of `e`, evaluated now, as a literal term. -/
elab "unpack% " e:term : term => do
  let v ← elabTerm e none
  synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  let ty ← instantiateMVars (← inferType v)
  let inst ← synthInstance (mkApp (mkConst ``ToExpr [Level.zero]) ty)
  let r ← unsafe evalExpr Expr (mkConst ``Expr) (mkApp3 (mkConst ``ToExpr.toExpr [Level.zero]) ty inst v)
  literal r

end NoCompiler.Rel.Unpack
