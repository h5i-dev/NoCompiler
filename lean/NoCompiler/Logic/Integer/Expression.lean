/-!
Integer index expressions: variables (numbered), valuations into the integers, and linear
expressions `c0 + c1·x1 + …` with their evaluation. ISA-independent; the type languages and the
checkers' arithmetic build on it.
-/
namespace NoCompiler.Logic

/-- Index variables are numbered. -/
abbrev Var := Nat
/-- A valuation of the index variables. -/
abbrev Val := Var → Int

/-- `const + Σ c·x`. -/
structure IExpr where
  const : Int
  terms : List (Int × Var) := []
  deriving DecidableEq, Repr

namespace IExpr
def eval (ι : Val) (e : IExpr) : Int := e.const + (e.terms.map fun t => t.1 * ι t.2).sum

def lit (c : Int) : IExpr := ⟨c, []⟩
def var (x : Var) : IExpr := ⟨0, [(1, x)]⟩
def add (a b : IExpr) : IExpr := ⟨a.const + b.const, a.terms ++ b.terms⟩
def smul (k : Int) (a : IExpr) : IExpr := ⟨k * a.const, a.terms.map fun t => (k * t.1, t.2)⟩
def sub (a b : IExpr) : IExpr := a.add (b.smul (-1))
/-- The variables the expression mentions. -/
def vars (e : IExpr) : List Var := e.terms.map (·.2)

@[simp] theorem eval_lit (ι : Val) (c : Int) : (lit c).eval ι = c := by simp [lit, eval]
@[simp] theorem eval_var (ι : Val) (x : Var) : (var x).eval ι = ι x := by simp [var, eval]

theorem sum_map_smul (k : Int) (l : List (Int × Var)) (ι : Val) :
    ((l.map fun t => (k * t.1, t.2)).map fun t => t.1 * ι t.2).sum =
      k * (l.map fun t => t.1 * ι t.2).sum := by
  induction l with
  | nil => simp
  | cons h t ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, Int.mul_add, Int.mul_assoc]

@[simp] theorem eval_add (ι : Val) (a b : IExpr) : (a.add b).eval ι = a.eval ι + b.eval ι := by
  simp only [add, eval, List.map_append, List.sum_append]; omega

@[simp] theorem eval_smul (ι : Val) (k : Int) (a : IExpr) : (a.smul k).eval ι = k * a.eval ι := by
  simp only [smul, eval]; rw [sum_map_smul, Int.mul_add]

@[simp] theorem eval_sub (ι : Val) (a b : IExpr) : (a.sub b).eval ι = a.eval ι - b.eval ι := by
  simp only [sub, eval_add, eval_smul]; omega
end IExpr

end NoCompiler.Logic
