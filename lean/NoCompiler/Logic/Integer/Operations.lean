import NoCompiler.Logic.Integer.Presburger

/-!
Operations on integer expressions and constraints that the type checkers share: substitution
(`Subst`, `IExpr.subst`, `Constr.subst`, the valuation after it), the variables and the largest
variable of an expression or constraint and congruence of evaluation below it, syntactic
equality as linear forms, and the smart constructors and normal forms of constraints
(`mkAnd`, `fold`, `conjuncts`, `pins`). ISA-independent.
-/
namespace NoCompiler.Logic

abbrev Subst := List (Var × IExpr)

end NoCompiler.Logic
namespace NoCompiler.Logic.IExpr
def substT (θ : Subst) : List (Int × Var) → IExpr
  | [] => lit 0
  | (a, x) :: r =>
    match θ.lookup x with
    | some e => (e.smul a).add (substT θ r)
    | none => (IExpr.mk 0 [(a, x)]).add (substT θ r)

def subst (θ : Subst) (e : IExpr) : IExpr := (lit e.const).add (substT θ e.terms)

/-- The valuation after `θ`: its variables take the values of their images. -/
def upd (ι : Val) (θ : Subst) : Val := fun x =>
  match θ.lookup x with
  | some e => e.eval ι
  | none => ι x

theorem eval_substT (ι : Val) (θ : Subst) (ts : List (Int × Var)) :
    (substT θ ts).eval ι = (ts.map fun t => t.1 * upd ι θ t.2).sum := by
  induction ts with
  | nil => simp [substT]
  | cons t r ih =>
    obtain ⟨a, x⟩ := t
    simp only [substT, List.map_cons, List.sum_cons]
    cases h : θ.lookup x with
    | some e => rw [eval_add, ih]; simp [upd, h]
    | none => rw [eval_add, ih]; simp [eval, upd, h]

@[simp] theorem eval_subst (ι : Val) (θ : Subst) (e : IExpr) :
    (e.subst θ).eval ι = e.eval (upd ι θ) := by
  rw [subst, eval_add, eval_lit, eval_substT]; rfl

/-- `a = b` as linear forms: then equal under every valuation. -/
def same (a b : IExpr) : Bool := (a.sub b).toLin == ⟨0, []⟩

theorem eval_of_same {a b : IExpr} (h : same a b = true) (ι : Val) : a.eval ι = b.eval ι := by
  unfold same at h
  have := congrArg (Lin.eval ι) (eq_of_beq h)
  rw [eval_toLin, eval_sub] at this
  simp [Lin.eval, Lin.evalT] at this
  omega

/-- A bare variable `x`. -/
def asVar (e : IExpr) : Option Var :=
  match e with
  | ⟨0, [(1, x)]⟩ => some x
  | _ => none

def maxVar (e : IExpr) : Nat := e.terms.foldr (fun t m => max t.2 m) 0
end NoCompiler.Logic.IExpr

namespace NoCompiler.Logic.Constr
def subst (θ : Subst) : Constr → Constr
  | tt => tt
  | ff => ff
  | le a b => le (a.subst θ) (b.subst θ)
  | eq a b => eq (a.subst θ) (b.subst θ)
  | dvd c e => dvd c (e.subst θ)
  | and p q => and (p.subst θ) (q.subst θ)
  | or p q => or (p.subst θ) (q.subst θ)
  | not p => not (p.subst θ)
  | mul z x y => mul (z.subst θ) (x.subst θ) (y.subst θ)

@[simp] theorem eval_subst (ι : Val) (θ : Subst) (p : Constr) :
    (p.subst θ).eval ι = p.eval (IExpr.upd ι θ) := by
  induction p <;> simp_all [subst, eval]

def maxVar : Constr → Nat
  | tt | ff => 0
  | le a b | eq a b => max a.maxVar b.maxVar
  | dvd _ e => e.maxVar
  | and p q | or p q => max p.maxVar q.maxVar
  | not p => p.maxVar
  | mul z x y => max z.maxVar (max x.maxVar y.maxVar)

def vars : Constr → List Var
  | tt | ff => []
  | le a b | eq a b => a.vars ++ b.vars
  | dvd _ e => e.vars
  | and p q | or p q => p.vars ++ q.vars
  | not p => p.vars
  | mul z x y => z.vars ++ x.vars ++ y.vars

/-- `a ≡ b (mod 2^64)`. -/
def eqMod (a b : IExpr) : Constr := dvd (2 ^ 64) (a.sub b)
/-- `ψ ⇒ φ`. -/
def imp (ψ φ : Constr) : Constr := or (not ψ) φ
end NoCompiler.Logic.Constr

namespace NoCompiler.Logic.Constr
def mkAnd : Constr → Constr → Constr
  | .tt, q => q
  | .ff, _ => .ff
  | p, .tt => p
  | _, .ff => .ff
  | p, q => .and p q

def mkOr : Constr → Constr → Constr
  | .tt, _ => .tt
  | .ff, q => q
  | _, .tt => .tt
  | p, .ff => p
  | p, q => .or p q

def mkNot : Constr → Constr
  | .tt => .ff
  | .ff => .tt
  | p => .not p

/-- Fold atoms whose linear form is constant to `tt`/`ff`, and `∧`/`∨`/`¬` with them. -/
def fold : Constr → Constr
  | .le a b => let l := (b.sub a).toLin
    if l.t.isEmpty then (if 0 ≤ l.c then .tt else .ff) else .le a b
  | .eq a b => let l := (a.sub b).toLin
    if l.t.isEmpty then (if l.c = 0 then .tt else .ff) else .eq a b
  | .dvd c e => let l := e.toLin
    if l.t.isEmpty then (if l.c % (c : Int) = 0 then .tt else .ff) else .dvd c e
  | .and p q => mkAnd p.fold q.fold
  | .or p q => mkOr p.fold q.fold
  | .not p => mkNot p.fold
  | p => p

/-- The disjuncts of a disjunction. -/
def disjuncts : Constr → List Constr
  | .or p q => p.disjuncts ++ q.disjuncts
  | .tt => [.tt]
  | .ff => [.ff]
  | .le a b => [.le a b]
  | .eq a b => [.eq a b]
  | .dvd c e => [.dvd c e]
  | .and p q => [.and p q]
  | .not p => [.not p]
  | .mul z x y => [.mul z x y]

/-- No case analysis in the normal form: no `∨`, and `¬` only of `≤` or `∣`. -/
def isConj : Constr → Bool
  | .or _ _ => false
  | .and p q => p.isConj && q.isConj
  | .not (.le _ _) => true
  | .not (.dvd _ _) => true
  | .not _ => false
  | _ => true

/-- The conjuncts of a conjunction. -/
def conjuncts : Constr → List Constr
  | .and p q => p.conjuncts ++ q.conjuncts
  | .tt => [.tt]
  | .ff => [.ff]
  | .le a b => [.le a b]
  | .eq a b => [.eq a b]
  | .dvd c e => [.dvd c e]
  | .or p q => [.or p q]
  | .not p => [.not p]
  | .mul z x y => [.mul z x y]

/-- A variable the constraint pins to a constant (a conjunct `x = c`). -/
def pinOf : Constr → Option (Var × Int)
  | .eq a b =>
    let l := (a.sub b).toLin
    match l.t with
    | [(x, 1)] => some (x, -l.c)
    | [(x, -1)] => some (x, l.c)
    | _ => none
  | .and p q => match p.pinOf with
    | some r => some r
    | none => q.pinOf
  | _ => none

/-- Every variable the constraint pins to a constant (its conjuncts `x = c`). -/
def pins : Constr → List (Var × Int)
  | .and p q => p.pins ++ q.pins
  | p => match p.pinOf with
    | some r => [r]
    | none => []
end NoCompiler.Logic.Constr

namespace NoCompiler.Logic

theorem foldr_max_le {α : Type} (g : α → Nat) : ∀ (l : List α) (a : α), a ∈ l →
    g a ≤ l.foldr (fun t m => max (g t) m) 0
  | [], _, h => by simp at h
  | b :: r, a, h => by
    simp only [List.mem_cons] at h; simp only [List.foldr_cons]
    rcases h with h | h
    · subst h; omega
    · have := foldr_max_le g r a h; omega

theorem IExpr.le_maxVar {e : IExpr} {x : Nat} (h : x ∈ e.vars) : x ≤ e.maxVar := by
  unfold vars at h; unfold maxVar
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  exact foldr_max_le (·.2) _ t ht

theorem Constr.eval_congr {ι ι' : Val} : ∀ (p : Constr), (∀ x ∈ p.vars, ι x = ι' x) →
    p.eval ι = p.eval ι'
  | .tt, _ | .ff, _ => rfl
  | .le a b, h | .eq a b, h => by
    simp only [vars, List.mem_append] at h
    simp only [eval, IExpr.eval_congr a (fun x hx => h x (.inl hx)),
      IExpr.eval_congr b (fun x hx => h x (.inr hx))]
  | .dvd c e, h => by simp only [vars] at h; simp only [eval, IExpr.eval_congr e h]
  | .and p q, h | .or p q, h => by
    simp only [vars, List.mem_append] at h
    simp only [eval, Constr.eval_congr p (fun x hx => h x (.inl hx)),
      Constr.eval_congr q (fun x hx => h x (.inr hx))]
  | .not p, h => by simp only [vars] at h; simp only [eval, Constr.eval_congr p h]
  | .mul z x y, h => by
    simp only [vars, List.mem_append] at h
    simp only [eval, IExpr.eval_congr z (fun v hv => h v (.inl (.inl hv))),
      IExpr.eval_congr x (fun v hv => h v (.inl (.inr hv))),
      IExpr.eval_congr y (fun v hv => h v (.inr hv))]

theorem Constr.le_maxVar : ∀ {p : Constr} {x : Nat}, x ∈ p.vars → x ≤ p.maxVar
  | .tt, _, h | .ff, _, h => by simp [vars] at h
  | .le a b, _, h | .eq a b, _, h => by
    simp only [vars, List.mem_append] at h; simp only [maxVar]
    rcases h with h | h
    · have := IExpr.le_maxVar h; omega
    · have := IExpr.le_maxVar h; omega
  | .dvd _ e, _, h => IExpr.le_maxVar h
  | .mul z x y, _, h => by
    simp only [vars, List.mem_append] at h; simp only [maxVar]
    rcases h with (h | h) | h
    · have := IExpr.le_maxVar h; omega
    · have := IExpr.le_maxVar h; omega
    · have := IExpr.le_maxVar h; omega
  | .and p q, _, h | .or p q, _, h => by
    simp only [vars, List.mem_append] at h; simp only [maxVar]
    rcases h with h | h
    · have := Constr.le_maxVar h; omega
    · have := Constr.le_maxVar h; omega
  | .not p, _, h => Constr.le_maxVar (p := p) h

theorem Constr.holds_congr {ι ι' : Val} {p : Constr} (h : ∀ x ≤ p.maxVar, ι x = ι' x) :
    p.holds ι ↔ p.holds ι' := by
  unfold holds; rw [Constr.eval_congr p (fun x hx => h x (Constr.le_maxVar hx))]

theorem IExpr.eval_congr_max {ι ι' : Val} {e : IExpr} (h : ∀ x ≤ e.maxVar, ι x = ι' x) :
    e.eval ι = e.eval ι' := IExpr.eval_congr e (fun x hx => h x (IExpr.le_maxVar hx))

theorem Constr.eval_of_conjuncts {ι : Val} {p : Constr}
    (h : ∀ c ∈ p.conjuncts, c.eval ι = true) : p.eval ι = true := by
  induction p with
  | and p q ihp ihq =>
    simp only [Constr.eval, Bool.and_eq_true]
    exact ⟨ihp fun c hc => h c (by simp [Constr.conjuncts, hc]),
      ihq fun c hc => h c (by simp [Constr.conjuncts, hc])⟩
  | _ => exact h _ (by simp [Constr.conjuncts])
theorem Constr.holds_of_all {ι : Val} : ∀ {ps : List Constr}, (Constr.all ps).holds ι →
    ∀ p ∈ ps, p.holds ι
  | [], _, _, hp => nomatch hp
  | q :: qs, h, p, hp => by
    simp only [Constr.all, Constr.holds, Constr.eval, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact Constr.holds_of_all h.2 p hp

end NoCompiler.Logic

namespace NoCompiler.Logic.Constr
@[simp] theorem eval_mkAnd (ι : Val) (p q : Constr) : (mkAnd p q).eval ι = (p.eval ι && q.eval ι) := by
  unfold mkAnd; split <;> simp_all [eval]

@[simp] theorem eval_mkOr (ι : Val) (p q : Constr) : (mkOr p q).eval ι = (p.eval ι || q.eval ι) := by
  unfold mkOr; split <;> simp_all [eval]

@[simp] theorem eval_mkNot (ι : Val) (p : Constr) : (mkNot p).eval ι = !p.eval ι := by
  unfold mkNot; split <;> simp_all [eval]

theorem eval_fold (ι : Val) (p : Constr) : p.fold.eval ι = p.eval ι := by
  induction p with
  | le a b =>
    simp only [fold]
    split
    · rename_i ht
      have he := IExpr.eval_toLin ι (b.sub a)
      simp only [Lin.eval, List.isEmpty_iff.1 ht, Lin.evalT, IExpr.eval_sub] at he
      split <;> simp [eval] <;> omega
    · rfl
  | eq a b =>
    simp only [fold]
    split
    · rename_i ht
      have he := IExpr.eval_toLin ι (a.sub b)
      simp only [Lin.eval, List.isEmpty_iff.1 ht, Lin.evalT, IExpr.eval_sub] at he
      split <;> simp [eval] <;> omega
    · rfl
  | dvd c e =>
    simp only [fold]
    split
    · rename_i ht
      have he := IExpr.eval_toLin ι e
      simp only [Lin.eval, List.isEmpty_iff.1 ht, Lin.evalT] at he
      have he' : e.eval ι = e.toLin.c := by omega
      split <;> simp_all [eval]
    · rfl
  | and p q ihp ihq => simp only [fold, eval_mkAnd, ihp, ihq, eval]
  | or p q ihp ihq => simp only [fold, eval_mkOr, ihp, ihq, eval]
  | not p ih => simp only [fold, eval_mkNot, ih, eval]
  | tt => rfl
  | ff => rfl
  | mul z x y => rfl

theorem disjuncts_holds {ι : Val} {p : Constr} (h : p.eval ι = true) :
    ∃ d ∈ p.disjuncts, d.eval ι = true := by
  induction p with
  | or p q ihp ihq =>
    simp only [eval, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨d, hd, hh⟩ := ihp h; exact ⟨d, by simp [disjuncts, hd], hh⟩
    · obtain ⟨d, hd, hh⟩ := ihq h; exact ⟨d, by simp [disjuncts, hd], hh⟩
  | _ => exact ⟨_, by simp [disjuncts], h⟩

theorem eval_of_disjunct {ι : Val} {p d : Constr} (hd : d ∈ p.disjuncts) (h : d.eval ι = true) :
    p.eval ι = true := by
  induction p with
  | or p q ihp ihq =>
    simp only [disjuncts, List.mem_append] at hd
    simp only [eval, Bool.or_eq_true]
    rcases hd with hd | hd
    · exact .inl (ihp hd)
    · exact .inr (ihq hd)
  | _ => simp only [disjuncts, List.mem_singleton] at hd; subst hd; exact h

theorem eval_of_conjunct {ι : Val} {p c : Constr} (hc : c ∈ p.conjuncts) (h : p.eval ι = true) :
    c.eval ι = true := by
  induction p with
  | and p q ihp ihq =>
    simp only [conjuncts, List.mem_append] at hc
    simp only [eval, Bool.and_eq_true] at h
    rcases hc with hc | hc
    · exact ihp hc h.1
    · exact ihq hc h.2
  | _ => simp only [conjuncts, List.mem_singleton] at hc; subst hc; exact h

theorem conjuncts_holds {ι : Val} {p : Constr} (h : ∀ c ∈ p.conjuncts, c.eval ι = true) :
    p.eval ι = true := by
  induction p with
  | and p q ihp ihq =>
    simp only [conjuncts, List.mem_append] at h
    simp only [eval, Bool.and_eq_true]
    exact ⟨ihp fun c hc => h c (.inl hc), ihq fun c hc => h c (.inr hc)⟩
  | _ => exact h _ (by simp [conjuncts])

theorem pinOf_sound {ι : Val} {p : Constr} {x : Var} {v : Int} (hp : p.pinOf = some (x, v))
    (h : p.eval ι = true) : ι x = v := by
  induction p with
  | eq a b =>
    simp only [pinOf] at hp
    simp only [eval, decide_eq_true_eq] at h
    have he := IExpr.eval_toLin ι (a.sub b)
    simp only [IExpr.eval_sub] at he
    split at hp
    · rename_i y ht
      simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      simp only [Lin.eval, ht, Lin.evalT] at he; omega
    · rename_i y ht
      simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      simp only [Lin.eval, ht, Lin.evalT] at he; omega
    · cases hp
  | and p q ihp ihq =>
    simp only [eval, Bool.and_eq_true] at h
    simp only [pinOf] at hp
    split at hp
    · rename_i r hr
      simp only [Option.some.injEq] at hp; subst hp; exact ihp hr h.1
    · exact ihq hp h.2
  | _ => simp [pinOf] at hp

theorem pins_sound {ι : Val} {p : Constr} (h : p.eval ι = true) :
    ∀ r ∈ p.pins, ι r.1 = r.2 := by
  induction p with
  | and p q ihp ihq =>
    simp only [eval, Bool.and_eq_true] at h
    intro r hr
    simp only [pins, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ihp h.1 r hr
    · exact ihq h.2 r hr
  | _ =>
    intro r hr
    simp only [pins] at hr
    split at hr
    · rename_i r' hpin
      simp only [List.mem_singleton] at hr; subst hr
      exact pinOf_sound hpin h
    · simp at hr

end NoCompiler.Logic.Constr

namespace NoCompiler.Logic

/-! ### Validity of queries (residual obligations) -/

/-- `Ψ ⊢ ψ` under every valuation: the entailment a residual obligation states. -/
def Query.Valid (q : Query) : Prop :=
  ∀ ι : Val, (∀ h ∈ q.hyps, h.holds ι) → q.goal.holds ι

/-- Every query holds under every valuation. -/
abbrev Query.AllValid (qs : List Query) : Prop := ∀ q ∈ qs, q.Valid

theorem Query.allValid_nil : Query.AllValid [] := fun _ h => nomatch h

theorem Query.allValid_cons {q : Query} {qs : List Query} (h : q.Valid) (t : Query.AllValid qs) :
    Query.AllValid (q :: qs) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact t x hx

/-- `∀ hv, P hv` from `P` at one proof `hv` (proof irrelevance: all proofs of `AllValid qs` are
    equal). `nocompiler_safe … assuming qs using h` checks the function with the lemmas of the
    closed proof `h` (a theorem proved beforehand), not of a variable: every term the kernel
    reduces is then closed, which it reduces much faster. -/
theorem Query.forall_of_valid {qs : List Query} {P : Query.AllValid qs → Prop}
    (hv : Query.AllValid qs) (h : P hv) : ∀ hv', P hv' := fun _ => h

/-- An expression in constructor form (as the Rust export writes them) evaluated. -/
theorem IExpr.eval_mk (ι : Val) (c : Int) (ts : List (Int × Var)) :
    IExpr.eval ι ⟨c, ts⟩ = c + (ts.map fun t => t.1 * ι t.2).sum := rfl

theorem IExpr.eval_of_terms_nil {e : IExpr} (h : e.terms.isEmpty = true) (ι : Val) :
    e.eval ι = e.const := by
  obtain ⟨c, ts⟩ := e
  simp only [List.isEmpty_iff] at h
  subst h; simp [IExpr.eval]

end NoCompiler.Logic
