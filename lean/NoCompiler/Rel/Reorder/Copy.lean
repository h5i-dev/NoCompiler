import NoCompiler.Rel.Symbolic.Sound

/-!
Two copies of a cut's terms, for the reorder rule's injectivity query: a memory-free term over
the entry registers (`var i`, `i < 32`) and cut variables below `lim` (`Tm.pure`) depends only on
those words (`pure_eval`); `Tm.shift off` renames the cut variables `i ↦ i + off` (`shift_eval`),
so one valuation can hold two visits' variables side by side.
-/
set_option linter.unusedSimpArgs false

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel

/-- No segment-start registers, memory or uninterpreted functions; variables below `lim`. -/
def Tm.pure (lim : Nat) : Tm → Bool
  | .var i => decide (i < lim)
  | .lit _ | .blit _ => true
  | .rop _ a b | .rwop _ a b | .br _ a b => Tm.pure lim a && Tm.pure lim b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => Tm.pure lim a
  | .ite c a b => Tm.pure lim c && Tm.pure lim a && Tm.pure lim b
  | .hv .. | .mvar _ | .ld .. | .st .. | .uf .. => false

/-- Cut variables (from 32 on) renamed `i ↦ i + off`. -/
def Tm.shift (off : Nat) : Tm → Tm
  | .var i => if 32 ≤ i then .var (i + off) else .var i
  | .rop op a b => .rop op (Tm.shift off a) (Tm.shift off b)
  | .rwop op a b => .rwop op (Tm.shift off a) (Tm.shift off b)
  | .br op a b => .br op (Tm.shift off a) (Tm.shift off b)
  | .uop op a => .uop op (Tm.shift off a)
  | .sh op a n => .sh op (Tm.shift off a) n
  | .shw op a n => .shw op (Tm.shift off a) n
  | .b2w a => .b2w (Tm.shift off a)
  | .bnot a => .bnot (Tm.shift off a)
  | .ite c a b => .ite (Tm.shift off c) (Tm.shift off a) (Tm.shift off b)
  | t => t

theorem pure_eval {lim : Nat} {ρ ρ' : Env} (hw : ∀ i, i < lim → ρ.w i = ρ'.w i) :
    ∀ t : Tm, Tm.pure lim t = true → t.eval ρ = t.eval ρ' := by
  intro t ht
  induction t with
  | var i => simp only [Tm.pure, decide_eq_true_eq] at ht; simp [Tm.eval, hw i ht]
  | lit | blit => rfl
  | hv | mvar | ld | st | uf => simp [Tm.pure] at ht
  | _ => simp_all [Tm.pure, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

/-- The valuation a shifted term reads: the cut variables from `off` up. -/
def Env.unshift (off : Nat) (ρ : Env) : Env :=
  { ρ with w := fun i => if 32 ≤ i then ρ.w (i + off) else ρ.w i }

theorem shift_eval (off : Nat) (ρ : Env) :
    ∀ t : Tm, Tm.pure lim t = true → (Tm.shift off t).eval ρ = t.eval (Env.unshift off ρ) := by
  intro t ht
  induction t with
  | var i =>
    by_cases h : 32 ≤ i <;> simp [Tm.shift, Tm.eval, Env.unshift, h]
  | lit | blit => rfl
  | hv | mvar | ld | st | uf => simp [Tm.pure] at ht
  | _ => simp_all [Tm.pure, Tm.shift, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

end NoCompiler.Rel.Reorder
