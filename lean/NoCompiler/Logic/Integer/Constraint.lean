import NoCompiler.Logic.Integer.Expression

/-!
Quantifier-free Presburger constraints over integer index expressions (`≤`, `=`, `c ∣ e` under
`∧ ∨ ¬`, and a product form outside Presburger), evaluated as a `Bool`.
-/
namespace NoCompiler.Logic

/-- Quantifier-free Presburger constraints. -/
inductive Constr
  | tt
  | ff
  | le (a b : IExpr)
  | eq (a b : IExpr)
  /-- The positive constant `c` divides `e`. -/
  | dvd (c : Nat) (e : IExpr)
  | and (p q : Constr)
  | or (p q : Constr)
  | not (p : Constr)
  /-- A product: `z = x · y` (outside Presburger; the checker's own rules for it). -/
  | mul (z x y : IExpr)
  deriving DecidableEq, Repr

namespace Constr
/-- Evaluation is a `Bool`, so a guard can choose a list of regions. -/
def eval (ι : Val) : Constr → Bool
  | tt => true
  | ff => false
  | le a b => decide (a.eval ι ≤ b.eval ι)
  | eq a b => decide (a.eval ι = b.eval ι)
  | dvd c e => decide ((e.eval ι) % (c : Int) = 0)
  | and p q => p.eval ι && q.eval ι
  | or p q => p.eval ι || q.eval ι
  | not p => !p.eval ι
  | mul z x y => decide (z.eval ι = x.eval ι * y.eval ι)

def holds (ι : Val) (p : Constr) : Prop := p.eval ι = true

/-- `a < b`. -/
def lt (a b : IExpr) : Constr := le (a.add (IExpr.lit 1)) b
/-- The conjunction of a list. -/
def all : List Constr → Constr
  | [] => tt
  | p :: ps => and p (all ps)
end Constr

end NoCompiler.Logic
