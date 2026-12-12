import NoCompiler.Rel.Symbolic.Decision.Table.Normalized
import NoCompiler.Rel.Symbolic.Arithmetic.Decide

/-! Table rows proved by cutting-plane certificates found outside (the Rust exploration's
Fourier–Motzkin search). A row's premises and its negated claim, normalised as the checker spells
its literals, form a query (`refuteQuery`, or `refuteQueryX` with the extended tables); the row
comes with one certificate per branch of that query, and `refCheck` checks them. Lean computes
the query and checks the certificates; it does not search. `certRowsOk_sound`: rows whose
certificates check are valid (`TabNOk`). `rowBranches` is the query the outside search refutes. -/
namespace NoCompiler.Rel

/-- The literals a row's certificate refutes: the negated claim and the premises, normalised; with
    `xMark` first when the extended query is used. -/
def rowLits (x : Bool) (e : Path × Tm × Bool) : List (Tm × Bool) :=
  (if x then [xMark] else []) ++ (normLit (e.2.1, !e.2.2) :: e.1.map normLit)

/-- The linear branches the row's certificates refute (one certificate per branch). -/
def rowBranches (x : Bool) (e : Path × Tm × Bool) : List (List Typed.Lin) :=
  let L := rowLits x e
  if x then (refuteQueryX L).branches else (refuteQuery L).branches

/-- A row's certificate: the extended query or not, and one certificate per branch. -/
abbrev RowCert := Bool × List Typed.Cert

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

/-- A line per linear constraint `0 ≤ c + Σ a·x`: `c x:a x:a …`. -/
def linLine (l : Typed.Lin) : String :=
  String.intercalate " " (toString l.c :: l.t.map fun (v, a) => s!"{v}:{a}")

/-- The queries of the rows for the outside search: per row, its branches for the query kind
    `x` (plain or extended), each a block of constraint lines; a query with more than `cap`
    branches (the case splits multiply) is left out, as its row cannot be certified this way. -/
def rowQueries (tab : TabN) (x : Bool := false) (cap : Nat := 256) : String :=
  String.intercalate "\n" <| tab.zipIdx.flatMap fun (e, i) =>
    let L := rowLits x e
    let q := if x then refuteQueryX L else refuteQuery L
    if ((Typed.Constr.all q.hyps).and (.not q.goal)).dnfSize true > cap then
      [s!"row {i} {if x then 1 else 0} capped"]
    else
      let bs := q.branches
      s!"row {i} {if x then 1 else 0} {bs.length}" :: bs.flatMap fun b =>
        s!"branch {b.length}" :: b.map linLine

end NoCompiler.Rel
