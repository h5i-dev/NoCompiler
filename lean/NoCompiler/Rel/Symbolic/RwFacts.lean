import NoCompiler.Rel.Symbolic.Term
import NoCompiler.Rel.Checker.SoundExplore

/-!
A decider that first rewrites by the path's equalities: a literal `l == r` (true, both word terms,
`l` not a literal) replaces `l` by `r` in the query, then the decider runs on the result. Atoms
the arithmetic procedure keeps apart, such as a shape load `lw(M, OS + 8)` and the parameter `H`
it equals, then meet (`lw(M, OS + 8) * b` becomes `H * b`).
-/
namespace NoCompiler.Rel

/-- `t` with every occurrence of `l` (outermost first) replaced by `r`. -/
def rwT (l r : Tm) : Tm → Tm
  | .var i => if Tm.var i = l then r else .var i
  | .hv s k => if Tm.hv s k = l then r else .hv s k
  | .lit x => if Tm.lit x = l then r else .lit x
  | .blit b => if Tm.blit b = l then r else .blit b
  | .mvar j => if Tm.mvar j = l then r else .mvar j
  | .rop op a b => if Tm.rop op a b = l then r else .rop op (rwT l r a) (rwT l r b)
  | .rwop op a b => if Tm.rwop op a b = l then r else .rwop op (rwT l r a) (rwT l r b)
  | .uop op a => if Tm.uop op a = l then r else .uop op (rwT l r a)
  | .sh op a n => if Tm.sh op a n = l then r else .sh op (rwT l r a) n
  | .shw op a n => if Tm.shw op a n = l then r else .shw op (rwT l r a) n
  | .ld op m a => if Tm.ld op m a = l then r else .ld op (rwT l r m) (rwT l r a)
  | .uf k a b c => if Tm.uf k a b c = l then r else .uf k (rwT l r a) (rwT l r b) (rwT l r c)
  | .b2w c => if Tm.b2w c = l then r else .b2w (rwT l r c)
  | .br op a b => if Tm.br op a b = l then r else .br op (rwT l r a) (rwT l r b)
  | .bnot c => if Tm.bnot c = l then r else .bnot (rwT l r c)
  | .ite c a b => if Tm.ite c a b = l then r else .ite (rwT l r c) (rwT l r a) (rwT l r b)
  | .st w m a v => if Tm.st w m a v = l then r else .st w (rwT l r m) (rwT l r a) (rwT l r v)

theorem rwT_eval {l r : Tm} {ρ : Env} (h : l.eval ρ = r.eval ρ) :
    ∀ t, (rwT l r t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | _ =>
    simp only [rwT]; split
    · rename_i he; rw [← h, ← he]
    · simp_all [Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

/-- The path's usable equalities, as rewrites. -/
def rwOf : Tm × Bool → Option (Tm × Tm)
  | (.br .beq l r, true) => cond (l.isW && r.isW) (some (l, r)) none
  | _ => none

/-- `t` rewritten by the path's equalities, in order. -/
def rwP (P : Path) (t : Tm) : Tm :=
  P.foldl (fun t q => match rwOf q with | some (l, r) => rwT l r t | none => t) t

theorem rwOf_eval {q : Tm × Bool} {l r : Tm} (h : rwOf q = some (l, r)) {ρ : Env}
    (hq : q.1.B ρ = q.2) : l.eval ρ = r.eval ρ := by
  obtain ⟨c, b⟩ := q
  cases c <;> cases b <;> simp only [rwOf] at h <;> try cases h
  rename_i op l' r'
  cases op <;> simp only [rwOf] at h <;> try cases h
  cases hc : (l'.isW && r'.isW) <;> rw [hc] at h <;> simp only [cond] at h <;> try cases h
  simp only [Bool.and_eq_true] at hc
  rw [Tm.eval_of_isW hc.1 ρ, Tm.eval_of_isW hc.2 ρ]
  simp only [Tm.B, Tm.eval, evalBr, V.B_b, Tm.eval_W] at hq
  simpa using hq

theorem rwP_eval {P : Path} {ρ : Env} (hP : P.Holds ρ) : ∀ t, (rwP P t).eval ρ = t.eval ρ := by
  intro t
  unfold rwP
  suffices ∀ (Q : Path) (t : Tm), (∀ q ∈ Q, q.1.B ρ = q.2) →
      (Q.foldl (fun t q => match rwOf q with | some (l, r) => rwT l r t | none => t) t).eval ρ =
        t.eval ρ from this P t hP
  intro Q
  induction Q with
  | nil => intro t _; rfl
  | cons q Q ih =>
    intro t hQ
    simp only [List.foldl_cons]
    rw [ih _ (fun q' hq' => hQ q' (List.mem_cons_of_mem _ hq'))]
    split
    · rename_i l r hlr
      exact rwT_eval (rwOf_eval hlr (hQ q List.mem_cons_self)) t
    · rfl

/-- `d` asked on the query rewritten by the path's equalities, else on the query itself. -/
def decRw (d : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  match d P (rwP P c) with
  | some b => some b
  | none => d P c

theorem decRw_sound {d : Path → Tm → Option Bool} (hd : DecSound d) : DecSound (decRw d) := by
  intro ρ P c b h hP
  unfold decRw at h
  cases hb : d P (rwP P c) with
  | some b' =>
    rw [hb] at h; cases h
    have := hd ρ P _ _ hb hP
    simp only [Tm.B] at this ⊢
    rw [← rwP_eval hP c]; exact this
  | none => rw [hb] at h; exact hd ρ P c b h hP

end NoCompiler.Rel
