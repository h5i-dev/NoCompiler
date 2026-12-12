import NoCompiler.Deployment.RV64.ControlFlow.JumpCoverage
open NoCompiler.ISA.RV64.Rel

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context

/-- A listed immediate pair whose first hardware step reaches the proposed jump. -/
def HasPairPredecessor (E : SysEnv) (img : NoCompiler.ISA.RV64.Mixed.Image) (P : Dom) (s0 : NoCompiler.ISA.RV64.Mixed.State)
    (pairs : List (Word × Word × Word)) (b : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  ∃ a q t, (a.integer.pc, q, t) ∈ pairs ∧ ReachedM E img P s0 a ∧
    NoCompiler.ISA.RV64.Mixed.Step img Perm.top a b

/-- The allowed-edge condition on reached sensitive jumps whose runtime provenance has not been
accounted for by an immediate-pair certificate. -/
def ResidualJumpHyp (E : SysEnv) (img : NoCompiler.ISA.RV64.Mixed.Image) (P : Dom) (s0 : NoCompiler.ISA.RV64.Mixed.State)
    (sensitive : Word → Prop) (pairs : List (Word × Word × Word))
    (allowed : Word → Word → Prop) : Prop :=
  ∀ b c, ReachedM E img P s0 b → inP P b → NoCompiler.ISA.RV64.Mixed.Step img Perm.top b c →
    Dynamic img b → live c → sensitive c.integer.pc →
    ¬ HasPairPredecessor E img P s0 pairs b → allowed b.integer.pc c.integer.pc

theorem PairJumpCoverage.toResidual {E : SysEnv} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Dom}
    {s0 : NoCompiler.ISA.RV64.Mixed.State} {sensitive : Word → Prop} {pairs : List (Word × Word × Word)}
    {allowed : Word → Word → Prop} (h : PairJumpCoverage E img P s0 sensitive pairs) :
    ResidualJumpHyp E img P s0 sensitive pairs allowed :=
  fun b c hr hp st hd hl hz hn => (hn (h b c hr hp st hd hl hz)).elim

theorem ResidualJumpHyp.allowed {E : SysEnv} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Dom}
    {s0 : NoCompiler.ISA.RV64.Mixed.State} {sensitive : Word → Prop} {pairs : List (Word × Word × Word)}
    {allowed : Word → Word → Prop}
    (h : ResidualJumpHyp E img P s0 sensitive pairs allowed)
    (check : pairs.all (fun (p, q, t) => pairJump img.fetch p == some (q, t)) = true)
    (edges : ∀ p q t, (p, q, t) ∈ pairs → allowed q t)
    {b c : NoCompiler.ISA.RV64.Mixed.State} (hr : ReachedM E img P s0 b) (hp : inP P b)
    (st : NoCompiler.ISA.RV64.Mixed.Step img Perm.top b c) (hd : Dynamic img b) (hl : live c)
    (hz : sensitive c.integer.pc) : allowed b.integer.pc c.integer.pc := by
  by_cases hprev : HasPairPredecessor E img P s0 pairs b
  · obtain ⟨a, q, t, hm, _, hs⟩ := hprev
    obtain ⟨hb, hc⟩ := pairJump_sound (beq_iff_eq.mp (List.all_eq_true.mp check _ hm)) hs st
    rw [hb, hc]
    exact edges _ _ _ hm
  · exact h b c hr hp st hd hl hz hprev

end NoCompiler.Deployment.RV64
