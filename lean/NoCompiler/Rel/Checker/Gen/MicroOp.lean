import NoCompiler.Rel.Symbolic.MicroOp.Run
import NoCompiler.Rel.Checker.Gen.Sound

/-!
A symbolic run of lowered micro-operations (`Rel.Symbolic.MicroOp`) as one step of the generic
relational checker: `Result.finish` turns its outcome into a `Res`, and `Result.covers_finish`
gives the checker's `Covers` from the runner's coverage. In the `MicroOp` namespace so that
`result.finish` works on a `Result`.
-/
namespace NoCompiler.Rel.Symbolic.MicroOp

/-- Expose a completed lowered run to Gen. If the finalizer cannot describe a successor (for
    example, an unresolved jump), the whole instruction is unsupported by this path. -/
def Result.finish {S : Type} (result : Result NoCompiler.Rel.Tm S)
    (finish : S → Option NoCompiler.Rel.Side) : NoCompiler.Rel.Res :=
  match result with
  | .stuck => .stuck
  | .next q => match finish q with
    | some s => .next s
    | none => .stuck
  | .fork c t f => match finish t, finish f with
    | some t', some f' => .fork c t' f'
    | _, _ => .stuck

theorem Result.covers_finish {Img DomT S : Type} (M : NoCompiler.ISA.RV64.Rel.Gen.Mach Img DomT)
    {ρ : NoCompiler.Rel.Env} {ra : Nat} {t : M.S} {post : S → Prop}
    {result : Result NoCompiler.Rel.Tm S} {finish : S → Option NoCompiler.Rel.Side}
    (hfinish : ∀ {q side}, post q → finish q = some side → NoCompiler.ISA.RV64.Rel.Gen.Rep M ra ρ side t)
    (hresult : result.covers (fun c => c.B ρ) post) :
    NoCompiler.ISA.RV64.Rel.Gen.Covers M ra ρ t (result.finish finish) := by
  cases result with
  | stuck => exact True.intro
  | next q =>
    cases hq : finish q with
    | none => simp [Result.finish, hq, NoCompiler.ISA.RV64.Rel.Gen.Covers]
    | some side => simpa [Result.finish, hq, NoCompiler.ISA.RV64.Rel.Gen.Covers] using hfinish hresult hq
  | fork c q r =>
    cases hq : finish q <;> cases hr : finish r <;>
      simp only [Result.finish, hq, hr, NoCompiler.ISA.RV64.Rel.Gen.Covers] <;> try trivial
    cases hcond : c.B ρ with
    | false => exact Or.inr ⟨rfl, hfinish (by simpa [Result.covers, hcond] using hresult) hr⟩
    | true => exact Or.inl ⟨rfl, hfinish (by simpa [Result.covers, hcond] using hresult) hq⟩

end NoCompiler.Rel.Symbolic.MicroOp
