import NoCompiler.Rel.Symbolic.LemmaSound
import NoCompiler.Rel.Symbolic.RwFacts

/-!
32-bit operations that cannot wrap, made 64-bit. C code computes indices in `int`: `addw`/`mulw`,
atoms the linear procedure knows nothing about. Where the path bounds the operands (`y <u H`,
`H <=u 128`, ...) so that the result stays below `2^31`, `addw a b` is `a + b` and `mulw a b` is
`a * b` (`NLemma.addw_exact`, `mulw_exact`), and the index becomes a polynomial `norm` can compare
with the certificate's cell.

`ubF P n t` is an upper bound of `t`'s unsigned value wherever `P` holds: literals, sums and
products of bounded terms, and an atom's bound from the path's literals `t <u u`, `t <=u u`,
`t == u` (with `u` bounded in turn, `n` levels deep).
-/
namespace NoCompiler.Rel
open NLemma

def ubF (P : Path) : Nat → Tm → Option Nat
  | 0, _ => none
  | n + 1, t =>
    match t with
    | .lit x => some x.toNat
    | .rop .add a b => (ubF P n a).bind fun x => (ubF P n b).bind fun y =>
        if x + y < 2 ^ 64 then some (x + y) else none
    | .rop .mul a b => (ubF P n a).bind fun x => (ubF P n b).bind fun y =>
        if x * y < 2 ^ 64 then some (x * y) else none
    | .rwop .addw a b => (ubF P n a).bind fun x => (ubF P n b).bind fun y =>
        if x + y < 2 ^ 31 then some (x + y) else none
    | .rwop .mulw a b => (ubF P n a).bind fun x => (ubF P n b).bind fun y =>
        if x * y < 2 ^ 31 then some (x * y) else none
    | _ => P.findSome? fun q =>
        match q with
        | (.br .bltu a u, true) =>
          if a = t then (ubF P n u).bind fun k => if k = 0 then none else some (k - 1) else none
        | (.br .bgeu u a, true) => if a = t then ubF P n u else none
        | (.br .beq a u, true) => if a = t then ubF P n u else none
        | _ => none

theorem ubF_sound {P : Path} {ρ : Env} (hP : P.Holds ρ) :
    ∀ n t k, ubF P n t = some k → (t.W ρ).toNat ≤ k := by
  intro n
  induction n with
  | zero => intro t k h; simp [ubF] at h
  | succ n ih =>
    intro t k h
    -- an atom's bound from a path literal
    have hlit : (P.findSome? fun q =>
        match q with
        | (.br .bltu a u, true) =>
          if a = t then (ubF P n u).bind fun k => if k = 0 then none else some (k - 1) else none
        | (.br .bgeu u a, true) => if a = t then ubF P n u else none
        | (.br .beq a u, true) => if a = t then ubF P n u else none
        | _ => none) = some k → (t.W ρ).toNat ≤ k := by
      intro hf
      obtain ⟨q, hq, hfq⟩ := List.exists_of_findSome?_eq_some hf
      have hqv := hP q hq
      split at hfq
      · rename_i a u
        split at hfq
        · rename_i hat
          simp only [Option.bind_eq_some_iff] at hfq
          obtain ⟨k', hk', hk⟩ := hfq
          split at hk
          · cases hk
          · cases hk
            have := ih u k' hk'
            have hlt : (ltT a u).B ρ = true := hqv
            rw [ltT_B] at hlt
            simp at hlt; rw [← hat]; omega
        · cases hfq
      · rename_i u a
        split at hfq
        · rename_i hat
          have := ih u k hfq
          have hle : (leT a u).B ρ = true := hqv
          rw [leT_B] at hle
          simp at hle; rw [← hat]; omega
        · cases hfq
      · rename_i a u
        split at hfq
        · rename_i hat
          have := ih u k hfq
          have heq : (eqT a u).B ρ = true := hqv
          rw [eqT_B] at heq
          simp at heq; rw [← hat, heq]; exact this
        · cases hfq
      · cases hfq
    unfold ubF at h
    split at h
    · cases h; simp [Tm.W, Tm.eval]
    · rename_i a b
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      split at h
      · cases h
        have := ih a x hx; have := ih b y hy
        show (evalR .add (a.W ρ) (b.W ρ)).toNat ≤ _
        simp only [evalR, BitVec.toNat_add]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · cases h
    · rename_i a b
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      split at h
      · cases h
        have h1 := ih a x hx; have h2 := ih b y hy
        have hm := Nat.mul_le_mul h1 h2
        show (evalR .mul (a.W ρ) (b.W ρ)).toNat ≤ _
        simp only [evalR, BitVec.toNat_mul]
        rw [Nat.mod_eq_of_lt (by omega)]; exact hm
      · cases h
    · rename_i a b
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      split at h
      · cases h
        have := ih a x hx; have := ih b y hy
        show (evalRW .addw (a.W ρ) (b.W ρ)).toNat ≤ _
        rw [addw_exact _ _ (by omega), BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
      · cases h
    · rename_i a b
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      split at h
      · cases h
        have h1 := ih a x hx; have h2 := ih b y hy
        have hm := Nat.mul_le_mul h1 h2
        show (evalRW .mulw (a.W ρ) (b.W ρ)).toNat ≤ _
        rw [mulw_exact _ _ (by omega), BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]; exact hm
      · cases h
    · exact hlit h

/-- The fuel of the bounds. -/
def ubN : Nat := 8

/-- `t` with each `addw`/`mulw` whose operands the path bounds below `2^31` made 64-bit. -/
def wx (P : Path) : Tm → Tm
  | .rwop .addw a b =>
    let a' := wx P a; let b' := wx P b
    match ubF P ubN a', ubF P ubN b' with
    | some x, some y => if x + y < 2 ^ 31 then .rop .add a' b' else .rwop .addw a' b'
    | _, _ => .rwop .addw a' b'
  | .rwop .mulw a b =>
    let a' := wx P a; let b' := wx P b
    match ubF P ubN a', ubF P ubN b' with
    | some x, some y => if x * y < 2 ^ 31 then .rop .mul a' b' else .rwop .mulw a' b'
    | _, _ => .rwop .mulw a' b'
  | .rwop op a b => .rwop op (wx P a) (wx P b)
  | .rop op a b => .rop op (wx P a) (wx P b)
  | .uop op a => .uop op (wx P a)
  | .sh op a n => .sh op (wx P a) n
  | .shw op a n => .shw op (wx P a) n
  | .ld op m a => .ld op (wx P m) (wx P a)
  | .uf k a b c => .uf k (wx P a) (wx P b) (wx P c)
  | .b2w c => .b2w (wx P c)
  | .br op a b => .br op (wx P a) (wx P b)
  | .bnot c => .bnot (wx P c)
  | .ite c a b => .ite (wx P c) (wx P a) (wx P b)
  | .st w m a v => .st w (wx P m) (wx P a) (wx P v)
  | t => t

theorem wx_eval {P : Path} {ρ : Env} (hP : P.Holds ρ) : ∀ t, (wx P t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | rwop op a b iha ihb =>
    have hw : ∀ s, (Tm.eval ρ s).W = s.W ρ := fun _ => rfl
    cases op
    case addw =>
      simp only [wx]
      split
      · rename_i x y hx hy
        split
        · have h1 := ubF_sound hP _ _ _ hx; have h2 := ubF_sound hP _ _ _ hy
          simp only [Tm.W] at h1 h2
          rw [iha] at h1; rw [ihb] at h2
          simp only [Tm.eval, iha, ihb]
          rw [addw_exact _ _ (by omega)]; rfl
        · simp only [Tm.eval, iha, ihb]
      · simp only [Tm.eval, iha, ihb]
    case mulw =>
      simp only [wx]
      split
      · rename_i x y hx hy
        split
        · have h1 := ubF_sound hP _ _ _ hx; have h2 := ubF_sound hP _ _ _ hy
          simp only [Tm.W] at h1 h2
          rw [iha] at h1; rw [ihb] at h2
          simp only [Tm.eval, iha, ihb]
          rw [mulw_exact _ _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by assumption))]; rfl
        · simp only [Tm.eval, iha, ihb]
      · simp only [Tm.eval, iha, ihb]
    all_goals simp only [wx, Tm.eval, iha, ihb]
  | _ => simp_all [wx, Tm.eval, ← Tm.eval_B] <;> rfl

/-- `d` on the query rewritten by the path's equalities, 32-bit operations made exact and
    normalized; else `d` on the query itself. -/
def decWx (d : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  match d P (norm (wx P (rwP P c))) with
  | some b => some b
  | none => d P c

theorem decWx_sound {d : Path → Tm → Option Bool} (hd : DecSound d) : DecSound (decWx d) := by
  intro ρ P c b h hP
  unfold decWx at h
  cases hb : d P (norm (wx P (rwP P c))) with
  | some b' =>
    rw [hb] at h; cases h
    have := hd ρ P _ _ hb hP
    simp only [Tm.B] at this ⊢
    rw [norm_eval ρ, wx_eval hP, rwP_eval hP] at this
    exact this
  | none => rw [hb] at h; exact hd ρ P c b h hP

end NoCompiler.Rel
