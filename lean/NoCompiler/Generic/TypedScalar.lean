import NoCompiler.Typed.Checker.State

open NoCompiler.Logic
open NoCompiler.Typed

/-!
The register and fact layer of the shared point type (`Generic.Typed.Ty`,
`docs/implementation/soundness.md` step 1): variable bounds of expressions, constraints and point types,
their congruence under valuations that agree below the bound, and `List.lookup` facts for the
ordered register bindings. ISA-independent; the per-ISA point types add their slots, flags and
capabilities to `Ty.maxVar` and their own `Holds` fields.
-/
namespace NoCompiler.Typed

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p r ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hx; simp at hx h; subst hx; subst h; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_some_of_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : (a, b) ∈ l) : ∃ b', l.lookup a = some b' := by
  induction l with
  | nil => simp at h
  | cons p r ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.lookup]
    split
    · exact ⟨_, rfl⟩
    · rename_i hne
      rcases List.mem_cons.1 h with e | h
      · cases e; simp at hne
      · exact ih h

end NoCompiler.Typed

namespace NoCompiler.Generic.Typed
open NoCompiler.Typed NoCompiler.Machine

namespace Ty
variable {R : Type}

/-- The largest variable of the register bindings. -/
def regsMaxVar (S : Ty R) : Nat := S.regs.foldr (fun p m => max p.2.maxVar m) 0

/-- The largest variable of the facts. -/
def factsMaxVar (S : Ty R) : Nat := S.facts.foldr (fun p m => max p.maxVar m) 0

/-- Add facts in front (the order the checkers use). -/
def addFacts (S : Ty R) (ps : List Constr) : Ty R := { S with facts := ps ++ S.facts }

theorem le_regsMaxVar {S : Ty R} {p : R × IExpr} (hp : p ∈ S.regs) : p.2.maxVar ≤ S.regsMaxVar :=
  foldr_max_le (fun p : R × IExpr => p.2.maxVar) _ p hp

theorem le_factsMaxVar {S : Ty R} {p : Constr} (hp : p ∈ S.facts) : p.maxVar ≤ S.factsMaxVar :=
  foldr_max_le Constr.maxVar _ p hp

end Ty

/-- Register bindings only read variables up to their bound. -/
theorem RegsHold.congr {R : Type} {w : Nat} {S : Ty R} {read : R → BitVec w} {ι ι' : Val}
    (h : RegsHold S.regs read ι) (hag : ∀ x ≤ S.regsMaxVar, ι x = ι' x) : RegsHold S.regs read ι' := by
  intro p hp
  have hv := h p hp
  unfold HasIntW at hv ⊢
  rw [← IExpr.eval_congr_max (fun x hx => hag x (Nat.le_trans hx (Ty.le_regsMaxVar hp)))]
  exact hv

/-- Facts only read variables up to their bound. -/
theorem FactsHold.congr {R : Type} {S : Ty R} {ι ι' : Val}
    (h : FactsHold S.facts ι) (hag : ∀ x ≤ S.factsMaxVar, ι x = ι' x) : FactsHold S.facts ι' :=
  fun p hp => (Constr.holds_congr (fun x hx => hag x (Nat.le_trans hx (Ty.le_factsMaxVar hp)))).1 (h p hp)

/-- A bound register has its binding's value. -/
theorem RegsHold.lookup {R : Type} [BEq R] [LawfulBEq R] {w : Nat} {regs : List (R × IExpr)}
    {read : R → BitVec w} {ι : Val} (h : RegsHold regs read ι) {r : R} {e : IExpr}
    (he : regs.lookup r = some e) : HasIntW w ι (read r) e :=
  h (r, e) (lookup_mem he)

/-- Adding facts that hold keeps the facts holding. -/
theorem FactsHold.append {ps fs : List Constr} {ι : Val} (hp : FactsHold ps ι) (hf : FactsHold fs ι) :
    FactsHold (ps ++ fs) ι := by
  intro p h
  rcases List.mem_append.1 h with h | h
  · exact hp p h
  · exact hf p h

end NoCompiler.Generic.Typed
