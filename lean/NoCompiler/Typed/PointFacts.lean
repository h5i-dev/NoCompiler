import NoCompiler.Typed.Language.Basic
import NoCompiler.Core.Equiv

open NoCompiler.Logic

/-!
# Point facts: what a typed checker states at a program point (ISA-independent)

Each typed checker (RV64, AArch64, Thumb-2) has its own point type; what other checkers read
from it is the same, and is this interface:

* `PointFact`: registers that hold `int(e)` at the register width, Presburger facts over the
  type's variables, which entry register holds which variable, and the byte capabilities held
  (an identifier, whether exclusive, the bytes).
* `PointFact.Holds V w h ι`: its meaning for entry registers `w`, registers at the point `h` and
  the type's valuation `ι`.
* `PointFactMap`: the facts of a program, by pc (computable).
* `PointFacts.Sound step inD pc live regs facts s0 w`: the facts hold on the runs from `s0`:
  a live state reached at a pc that has facts satisfies them, for some valuation. A statement
  over a transition relation only (`Core.Steps`), no machine model.

A typed checker gives a `PointFactMap` for a program and proves `PointFacts.Sound` from its own
point invariant; consumers (the relational checker's cut facts, reorder, summaries, replay,
composition) use only these names.
-/
namespace NoCompiler.Typed

/-- `w : int(e)` at width `n`, for a word held in 64 bits (a narrower register zero-extended):
    the word is `e` modulo `2^n`. -/
def HasIntMod (n : Nat) (ι : Val) (w : BitVec 64) (e : IExpr) : Prop :=
  (w.toNat : Int) % 2 ^ n = e.eval ι % 2 ^ n

theorem hasIntMod_64 {ι : Val} {w : BitVec 64} {e : IExpr} : HasIntMod 64 ι w e ↔ HasInt ι w e :=
  Iff.rfl

/-- The ISA-independent content of a point type. Registers are numbered as the consumer's
    register file (`0 … 31`). -/
structure PointFact where
  /-- The register width: `int(e)` is `e` modulo `2^width`, capabilities lie below `2^width`.
      64 for RV64 and AArch64, 32 for Thumb-2 (whose registers are held zero-extended). -/
  width : Nat := 64
  /-- Register `r` holds `int(e)`: its value is `e` modulo `2^width`. -/
  regs : List (Nat × IExpr) := []
  /-- Constraints over the type's variables. -/
  facts : List Constr := []
  /-- Entry register `r` holds variable `x` (its entry value is `x`). -/
  ent : List (Nat × Var) := []
  /-- Byte capabilities held: an identifier, whether it is exclusive, its bytes. -/
  caps : List (Nat × Bool × BytesCap) := []

/-- The meaning of `V`: entry registers `w`, registers at the point `h`, valuation `ι`. -/
structure PointFact.Holds (V : PointFact) (w h : Nat → BitVec 64) (ι : Val) : Prop where
  facts : ∀ c ∈ V.facts, c.holds ι
  regs : ∀ p ∈ V.regs, HasIntMod V.width ι (h p.1) p.2
  ent : ∀ p ∈ V.ent, ι p.2 = ((w p.1).toNat : Int)
  caps : ∀ c ∈ V.caps, 0 ≤ c.2.2.base.eval ι ∧ 0 ≤ c.2.2.len.eval ι ∧
    c.2.2.base.eval ι + c.2.2.len.eval ι ≤ 2 ^ V.width
  sep : ∀ c ∈ V.caps, ∀ d ∈ V.caps, c.1 ≠ d.1 → c.2.1 = true →
    c.2.2.len.eval ι ≤ 0 ∨ d.2.2.len.eval ι ≤ 0 ∨
      c.2.2.base.eval ι + c.2.2.len.eval ι ≤ d.2.2.base.eval ι ∨
      d.2.2.base.eval ι + d.2.2.len.eval ι ≤ c.2.2.base.eval ι

/-- A program's point facts, by pc. -/
abbrev PointFactMap := BitVec 64 → Option PointFact

/-- The facts hold on the runs from `s0` inside `inD`: a live state reached at a pc that has
    facts satisfies them, with entry registers `w` and the state's registers. -/
def PointFacts.Sound {σ : Type} (step : σ → σ → Prop) (inD : σ → Prop) (pc : σ → BitVec 64)
    (live : σ → Prop) (regs : σ → Nat → BitVec 64) (facts : PointFactMap) (s0 : σ)
    (w : Nat → BitVec 64) : Prop :=
  ∀ u, Core.Steps step inD s0 u → live u → ∀ V, facts (pc u) = some V → ∃ ι, V.Holds w (regs u) ι

namespace PointFacts.Sound
variable {σ : Type} {step : σ → σ → Prop} {inD : σ → Prop} {pc : σ → BitVec 64}
  {live : σ → Prop} {regs : σ → Nat → BitVec 64} {facts : PointFactMap} {s0 : σ}
  {w : Nat → BitVec 64}

/-- The facts at a reached point. -/
theorem holds (h : Sound step inD pc live regs facts s0 w) {u : σ} (hs : Core.Steps step inD s0 u)
    (hl : live u) {V : PointFact} (hV : facts (pc u) = some V) : ∃ ι, V.Holds w (regs u) ι :=
  h u hs hl V hV

/-- Fewer facts are still sound. -/
theorem mono (h : Sound step inD pc live regs facts s0 w) {facts' : PointFactMap}
    (hsub : ∀ p V, facts' p = some V → facts p = some V) :
    Sound step inD pc live regs facts' s0 w :=
  fun u hs hl V hV => h u hs hl V (hsub _ V hV)

/-- Sound from a later start reached from `s0`. -/
theorem after (h : Sound step inD pc live regs facts s0 w) {s1 : σ}
    (h1 : Core.Steps step inD s0 s1) : Sound step inD pc live regs facts s1 w :=
  fun u hs hl V hV => h u (h1.trans hs) hl V hV

end PointFacts.Sound

end NoCompiler.Typed
