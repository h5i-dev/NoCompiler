import NoCompiler.Rel.Symbolic.Arithmetic.Decide
import NoCompiler.Rel.Reorder.Rule
import NoCompiler.Rel.Reorder.Unit
import NoCompiler.Rel.Summary.Buffer
import NoCompiler.Rel.Symbolic.LemmaSound
import NoCompiler.Rel.Symbolic.Arithmetic.Bits
import NoCompiler.Rel.Symbolic.Decision.Table.Normalized

/-! Expressions for a reorder side's ranks, bounds and cell addresses (`AExp`), over a head state's
    registers, 8-byte memory words and cut variables, with their evaluation and their terms. -/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen


/-- Expressions for ranks, bounds and cell addresses: over the head state's registers and its
    8-byte memory words at a register plus an offset (`slot`), and, for ranks and bounds only, the
    head cut's variables (`cvar`). -/
inductive AExp where
  | lit (w : Word)
  | reg (r : Nat)
  | slot (r : Nat) (k : Word)
  | cvar (v : Nat)
  | add (a b : AExp)
  | mul (a b : AExp)
  /-- A 32-bit operation, sign-extended (`addw`, `mulw`, …: a compiler's `int` arithmetic). -/
  | rw (op : RWOp) (a b : AExp)
  deriving DecidableEq, Repr

namespace AExp
/-- The value at a state with registers `g` and memory `m`; `cv` the cut variables. -/
def eval (g : Nat → Word) (m : Word → Byte) (cv : Nat → Word) : AExp → Word
  | lit w => w
  | reg r => g r
  | slot r k => loadVal .ld m (g r + k)
  | cvar v => cv v
  | add a b => a.eval g m cv + b.eval g m cv
  | mul a b => a.eval g m cv * b.eval g m cv
  | rw op a b => evalRW op (a.eval g m cv) (b.eval g m cv)

/-- As a term of a symbolic side; `cvT` the cut variables' terms. -/
def toTm (σ : Rel.Side) (cvT : Nat → Tm) : AExp → Tm
  | lit w => .lit w
  | reg r => Gen.get σ r
  | slot r k => .ld .ld σ.mem (.rop .add (Gen.get σ r) (.lit k))
  | cvar v => cvT v
  | add a b => .rop .add (a.toTm σ cvT) (b.toTm σ cvT)
  | mul a b => .rop .mul (a.toTm σ cvT) (b.toTm σ cvT)
  | rw op a b => .rwop op (a.toTm σ cvT) (b.toTm σ cvT)

/-- Registers below 32; cut variables only if `cv`. -/
def regsOk (cv : Bool) : AExp → Bool
  | lit _ => true
  | reg r | slot r _ => decide (r < 32)
  | cvar _ => cv
  | add a b | mul a b | rw _ a b => a.regsOk cv && b.regsOk cv

theorem toTm_W (ρ : Env) (σ : Rel.Side) (cvT : Nat → Tm) : ∀ e : AExp,
    (e.toTm σ cvT).W ρ = e.eval (fun r => (Gen.get σ r).W ρ) (σ.mem.M ρ) (fun v => (cvT v).W ρ)
  | lit _ => rfl
  | reg _ => rfl
  | slot _ _ => rfl
  | cvar _ => rfl
  | add a b => by
    show evalR .add ((a.toTm σ cvT).W ρ) ((b.toTm σ cvT).W ρ) = _
    rw [toTm_W ρ σ cvT a, toTm_W ρ σ cvT b]; simp [evalR, eval]
  | mul a b => by
    show evalR .mul ((a.toTm σ cvT).W ρ) ((b.toTm σ cvT).W ρ) = _
    rw [toTm_W ρ σ cvT a, toTm_W ρ σ cvT b]; simp [evalR, eval]
  | rw op a b => by
    show evalRW op ((a.toTm σ cvT).W ρ) ((b.toTm σ cvT).W ρ) = _
    rw [toTm_W ρ σ cvT a, toTm_W ρ σ cvT b]; rfl

theorem eval_congr {g g' : Nat → Word} {m : Word → Byte} {cv cv' : Nat → Word} {b : Bool} :
    ∀ e : AExp, e.regsOk b = true → (∀ r, r < 32 → g r = g' r) → (b = true → cv = cv') →
    e.eval g m cv = e.eval g' m cv'
  | lit _, _, _, _ => rfl
  | reg r, h, hg, _ => by simp [regsOk] at h; exact hg r h
  | slot r k, h, hg, _ => by simp [regsOk] at h; simp only [eval, hg r h]
  | cvar v, h, _, hc => by simp only [regsOk] at h; simp only [eval, hc h]
  | add a b, h, hg, hc => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg hc, eval_congr b h.2 hg hc]
  | mul a b, h, hg, hc => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg hc, eval_congr b h.2 hg hc]
  | rw _ a b, h, hg, hc => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg hc, eval_congr b h.2 hg hc]

/-- Cut variables only below `k`. -/
def cvBelow (k : Nat) : AExp → Bool
  | cvar v => decide (v < k)
  | add a b | mul a b | rw _ a b => a.cvBelow k && b.cvBelow k
  | _ => true

theorem eval_cvBelow {g : Nat → Word} {m : Word → Byte} {cv cv' : Nat → Word} {k : Nat}
    (h : ∀ v, v < k → cv v = cv' v) : ∀ e : AExp, e.cvBelow k = true → e.eval g m cv = e.eval g m cv'
  | lit _, _ | reg _, _ | slot _ _, _ => rfl
  | cvar v, he => by simp only [cvBelow, decide_eq_true_eq] at he; exact h v he
  | add a b, he | mul a b, he | rw _ a b, he => by
    simp only [cvBelow, Bool.and_eq_true] at he
    simp only [eval, eval_cvBelow h a he.1, eval_cvBelow h b he.2]
end AExp
end NoCompiler.Rel.Reorder
