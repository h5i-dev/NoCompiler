import NoCompiler.Rel.Symbolic.Sound
import NoCompiler.ISA.RV64.Rel.Checker.SoundExplore
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
RV64's side of the term lemmas (`Rel/Symbolic/Sound.lean`): register valuations of RV64 states
(`regN`, `uniEnv`, `substHv_eval`), the path checker's observation with separate initial
memories (`ObsFrom`) and the cuts' unary facts along RV64 runs (`Cert.UniFrom`, `Cert.Uni`).
-/
namespace NoCompiler.Rel

def regN (s : State) (r : Nat) : Word := if h : r < 32 then s.reg ⟨r, h⟩ else 0

/-- The valuation of a unary fact of side `side` at state `u` of the run entered in `s`: `var r`
    is the entry register, `hv side r` the register at `u`. -/
def uniEnv (side : Bool) (s u : State) : Env :=
  ⟨regN s, fun b r => if b = side then regN u r else 0, fun _ => s.mem, fun _ _ _ _ => 0⟩

theorem substHv_eval {σL σR : Side} {ρ : Env} {tr : List Event} {uL uR : State}
    (hL : σL.Rep ρ tr uL) (hR : σR.Rep ρ tr uR) (hhL : ∀ r, ρ.h false r = regN uL r)
    (hhR : ∀ r, ρ.h true r = regN uR r) : ∀ f, (substHv σL σR f).eval ρ = f.eval ρ := by
  intro f
  induction f with
  | hv b r =>
    by_cases hr : r < 32
    · cases b
      · by_cases hw : (σL.get ⟨r, hr⟩).isW = true
        · simp only [substHv, hr, dif_pos, Bool.false_eq_true, if_false, hw, if_true]
          rw [Tm.eval_of_isW hw]; simp only [Tm.eval, hhL, regN, hr, dif_pos]
          rw [hL.2.2.2.1 ⟨r, hr⟩]
        · simp [substHv, hr, hw]
      · by_cases hw : (σR.get ⟨r, hr⟩).isW = true
        · simp only [substHv, hr, dif_pos, if_true, hw]
          rw [Tm.eval_of_isW hw]; simp only [Tm.eval, hhR, regN, hr, dif_pos]
          rw [hR.2.2.2.1 ⟨r, hr⟩]
        · simp [substHv, hr, hw]
    · simp [substHv, hr]
  | var | lit | blit | mvar => rfl
  | _ => simp_all [substHv, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

/-- The path checker's observations with separate initial memories. -/
def ObsFrom (o : Obs) (s0 l r : State) (rightMem : Mem) : Prop :=
  l.pc = r.pc ∧ l.exit = r.exit ∧ l.trace = r.trace ∧
    (∀ reg ∈ o.outs, l.reg reg = r.reg reg) ∧
    (∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s0 o.zone).mem x → s0.mem x = rightMem x → l.mem x = r.mem x)

section
variable {dec : Path → Tm → Option Bool} {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}

/-- The cuts' unary facts hold of every state at the cut that the run entered in `s` reaches
    (the type checker's theorem, `Rel/Point.lean`). -/
def Cert.UniFrom (X : Cert) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (s t : State) :
    Prop :=
  ∀ C ∈ X.cuts,
    (C.retL = false → ∀ u, Steps cL DL s u → u.pc = C.pcL → u.exit = none →
      ∀ f ∈ C.uniL, uniOk false f = true → f.B (uniEnv false s u) = true) ∧
    (∀ u, Steps cR DR t u → u.pc = C.pcR → u.exit = none →
      ∀ f ∈ C.uniR, uniOk true f = true → f.B (uniEnv true s u) = true)

def Cert.Uni (X : Cert) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (eR : Word) (s : State) : Prop :=
  X.UniFrom cL DL cR DR s (s.setPc eR)

end

end NoCompiler.Rel
