import NoCompiler.Rel.Symbolic.Decision.Table.Normalized
import NoCompiler.Rel.Symbolic.Arithmetic.Decide

/-! Table rows proved by cutting-plane certificates found outside (the Rust exploration's
Fourier–Motzkin search). A row's premises and its negated claim, normalised as the checker spells
its literals, form a query (`refuteQuery`, or `refuteQueryX` with the extended tables); the row
comes with one certificate per branch of that query, and `refCheck` checks them. Lean computes
the query and checks the certificates; it does not search. `certRowsOk_sound`: rows whose
certificates check are valid (`TabNOk`). -/
namespace NoCompiler.Rel

/-- The literals a row's certificate refutes: the negated claim and the premises, normalised; with
    `xMark` first when the extended query is used. -/
def rowLits (x : Bool) (e : Path × Tm × Bool) : List (Tm × Bool) :=
  (if x then [xMark] else []) ++ (normLit (e.2.1, !e.2.2) :: e.1.map normLit)

/-- A row's certificate: the extended query or not, and one certificate per branch. -/
abbrev RowCert := Bool × List Logic.Cert

/-- Every row refuted by its certificate (rows and certificates in the same order). -/
def certRowsOk : TabN → List RowCert → Bool
  | [], [] => true
  | e :: es, (x, cs) :: rest => refCheck (rowLits x e) cs && certRowsOk es rest
  | _, _ => false

theorem rowLits_holds {x : Bool} {e : Path × Tm × Bool} {ρ : Env} (hP : Path.Holds ρ e.1)
    (hc : e.2.1.B ρ = !e.2.2) : ∀ q ∈ rowLits x e, q.1.B ρ = q.2 := by
  intro q hq
  simp only [rowLits, List.mem_append, List.mem_cons, List.mem_map] at hq
  rcases hq with hx | rfl | ⟨p, hp, rfl⟩
  · cases x
    · simp at hx
    · simp only [ite_true, List.mem_singleton] at hx
      subst hx; rfl
  · exact normLit_B ρ _ hc
  · exact normLit_B ρ p (hP p hp)

theorem certRowsOk_sound : ∀ {tab : TabN} {cs : List RowCert}, certRowsOk tab cs = true →
    TabNOk tab
  | [], [], _ => by intro e he; cases he
  | e :: es, (x, c) :: rest, h => by
    simp only [certRowsOk, Bool.and_eq_true] at h
    intro e' he' ρ hP
    rcases List.mem_cons.1 he' with rfl | he'
    · cases hv : e'.2.1.B ρ == e'.2.2
      · exfalso
        refine refCheck_sound h.1 ρ (rowLits_holds hP ?_)
        revert hv; cases e'.2.1.B ρ <;> cases e'.2.2 <;> simp
      · exact beq_iff_eq.1 hv
    · exact certRowsOk_sound h.2 e' he' ρ hP
  | [], _ :: _, h | _ :: _, [], h => by simp [certRowsOk] at h

end NoCompiler.Rel
