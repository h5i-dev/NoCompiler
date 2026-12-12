import NoCompiler.Rel.Symbolic.Term

/-!
Pure word terms (no memory, start registers or uninterpreted functions): their value depends only
on the word variables that occur in them.
-/
namespace NoCompiler.Rel
namespace Tm

/-- No memory, no start register, no uninterpreted function. -/
def pure' : Tm → Bool
  | .var _ | .lit _ | .blit _ => true
  | .rop _ a b | .rwop _ a b | .br _ a b => a.pure' && b.pure'
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => a.pure'
  | .ite c a b => c.pure' && a.pure' && b.pure'
  | _ => false

/-- `var i` occurs. -/
def occ (i : Nat) : Tm → Bool
  | .var j => i == j
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => a.occ i || b.occ i
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => a.occ i
  | .ite c a b | .st _ c a b | .uf _ c a b => c.occ i || a.occ i || b.occ i
  | _ => false

/-- The word variables that occur. -/
def vars : Tm → List Nat
  | .var j => [j]
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => a.vars ++ b.vars
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => a.vars
  | .ite c a b | .st _ c a b | .uf _ c a b => c.vars ++ a.vars ++ b.vars
  | _ => []

theorem occ_vars {i : Nat} : ∀ {t : Tm}, t.occ i = true → i ∈ t.vars := by
  intro t
  induction t with
  | var j => intro h; simp only [occ, beq_iff_eq] at h; simp [vars, h]
  | rop _ a b iha ihb | rwop _ a b iha ihb | br _ a b iha ihb | ld _ a b iha ihb =>
    intro h; simp only [occ, Bool.or_eq_true] at h; simp only [vars, List.mem_append]
    rcases h with h | h
    · exact Or.inl (iha h)
    · exact Or.inr (ihb h)
  | uop _ a iha | sh _ a _ iha | shw _ a _ iha | b2w a iha | bnot a iha =>
    intro h; simp only [occ] at h; simp only [vars]; exact iha h
  | ite c a b ihc iha ihb | st _ c a b ihc iha ihb | uf _ c a b ihc iha ihb =>
    intro h; simp only [occ, Bool.or_eq_true] at h; simp only [vars, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (ihc h))
    · exact Or.inl (Or.inr (iha h))
    · exact Or.inr (ihb h)
  | _ => intro h; simp [occ] at h

theorem eval_congr_pure {ρ ρ' : Env} : ∀ (t : Tm), t.pure' = true →
    (∀ i, t.occ i = true → ρ.w i = ρ'.w i) → t.eval ρ = t.eval ρ' := by
  intro t
  induction t with
  | var j => intro _ h; simp [eval, h j (by simp [occ])]
  | lit => intro _ _; rfl
  | blit => intro _ _; rfl
  | rop op a b iha ihb =>
    intro hp h; simp only [pure', Bool.and_eq_true] at hp
    simp only [eval, iha hp.1 (fun i hi => h i (by simp [occ, hi])),
      ihb hp.2 (fun i hi => h i (by simp [occ, hi]))]
  | rwop op a b iha ihb =>
    intro hp h; simp only [pure', Bool.and_eq_true] at hp
    simp only [eval, iha hp.1 (fun i hi => h i (by simp [occ, hi])),
      ihb hp.2 (fun i hi => h i (by simp [occ, hi]))]
  | br op a b iha ihb =>
    intro hp h; simp only [pure', Bool.and_eq_true] at hp
    simp only [eval, iha hp.1 (fun i hi => h i (by simp [occ, hi])),
      ihb hp.2 (fun i hi => h i (by simp [occ, hi]))]
  | uop op a iha =>
    intro hp h; simp only [pure'] at hp
    simp only [eval, iha hp (fun i hi => h i (by simp [occ, hi]))]
  | sh op a n iha =>
    intro hp h; simp only [pure'] at hp
    simp only [eval, iha hp (fun i hi => h i (by simp [occ, hi]))]
  | shw op a n iha =>
    intro hp h; simp only [pure'] at hp
    simp only [eval, iha hp (fun i hi => h i (by simp [occ, hi]))]
  | b2w a iha =>
    intro hp h; simp only [pure'] at hp
    simp only [eval, iha hp (fun i hi => h i (by simp [occ, hi]))]
  | bnot a iha =>
    intro hp h; simp only [pure'] at hp
    simp only [eval, iha hp (fun i hi => h i (by simp [occ, hi]))]
  | ite c a b ihc iha ihb =>
    intro hp h; simp only [pure', Bool.and_eq_true] at hp
    simp only [eval, ihc hp.1.1 (fun i hi => h i (by simp [occ, hi])),
      iha hp.1.2 (fun i hi => h i (by simp [occ, hi])),
      ihb hp.2 (fun i hi => h i (by simp [occ, hi]))]
  | _ => intro hp; simp [pure'] at hp

end Tm
end NoCompiler.Rel
