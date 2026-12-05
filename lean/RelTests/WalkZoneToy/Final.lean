import RelTests.WalkZoneToy.E2E
import NoCompiler.Rel.WalkSafe
/-
The zone toy with candidate `f′`: memory safety and total equivalence in one theorem
(`Walk.safe_equiv_set`), from the one-time facts (`Ctx.ok`, `Typed.chk`, `Typed.callPre`,
`Typed.indirect`) and the candidate's own (`Rel.chkR`, `Cand.cand`).
-/
namespace RelTests.WalkZoneToy.Final
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk RelTests.WalkZoneToy
open RelTests.WalkZoneToy.Cand (seg' seg_sz seg_code seg_noEc cand)

/-- **Safe(C[f′]) ∧ Equiv(C[f], C[f′])** from every admitted start of `main`. -/
theorem safe_equiv (TE : Typed.TokEnv) {s0 : State} {a : Typed.Val × Typed.TokFp}
    (he : Entry Typed.Dmain Typed.fn_main.entry s0) (hpre : (Typed.sig_main.spec TE).pre a s0) :
    Typed.Meets E2E.W' Typed.Dmain Typed.fn_main.entry TE Typed.sig_main ∧
    SafeFrom E2E.W' ((Typed.sig_main.spec TE).perm a s0) s0 ∧
    ∀ (Env : Walk.Env) {l : State}, Core.Run (StepE Env W Perm.top) Live s0 l →
      ∃ r, Core.Run (StepE Env E2E.W' Perm.top) Live s0 r ∧ l.exit = r.exit ∧ l.trace = r.trace :=
  safe_equiv_set (s' := seg') (pre := []) (fB := Typed.fn_f) (post := [Typed.fn_main])
    (fB' := Rel.fnR) ok rfl rfl seg_sz seg_noEc
    Typed.chk (by decide) Typed.main_in rfl
    (by rw [seg_code]; exact Rel.chkR) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) TE he hpre he.pc
    (fun Env => Typed.indirect TE he hpre Env)
    (fun Env => cand.box seg_code rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) TE
      (Typed.callPre TE he hpre Env))
    (fun Env => cand.boxT seg_code rfl rfl rfl rfl TE (Typed.callPre TE he hpre Env))

end RelTests.WalkZoneToy.Final

#print axioms RelTests.WalkZoneToy.Final.safe_equiv
