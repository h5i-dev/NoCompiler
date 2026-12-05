import RelTests.WalkToy.E2EEndptr
import NoCompiler.Rel.WalkSafe
/-
A second candidate `B″` of `sum` (`CandEndptr.lean`, end-pointer loop) with the same one-time facts
as `FinalAlt` (`Ctx.ok`, `Typed.chk`, `Typed.callPre`, `Typed.indirect`): one `CtxOk` and one
typed check of the original, reused across candidates. Per candidate: `RelEndptr.chkR`, its
words, its box (`CandEndptr.cand`).
-/
namespace RelTests.WalkToy.FinalEndptr
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk RelTests.WalkToy
open RelTests.WalkToy.CandEndptr (seg' seg_sz seg_code seg_noEc cand)

/-- **Safe(C[B′]) ∧ Equiv(C[B], C[B′])** from every admitted start of `main`. -/
theorem safe_equiv (TE : Typed.TokEnv) {s0 : State} {a : Typed.Val × Typed.TokFp}
    (he : Entry Typed.Dmain Typed.fn_main.entry s0) (hpre : (Typed.sig_main.spec TE).pre a s0) :
    Typed.Meets E2EEndptr.W' Typed.Dmain Typed.fn_main.entry TE Typed.sig_main ∧
    SafeFrom E2EEndptr.W' ((Typed.sig_main.spec TE).perm a s0) s0 ∧
    ∀ (Env : Walk.Env) {l : State}, Core.Run (StepE Env W Perm.top) Live s0 l →
      ∃ r, Core.Run (StepE Env E2EEndptr.W' Perm.top) Live s0 r ∧ l.exit = r.exit ∧ l.trace = r.trace :=
  safe_equiv_set (s' := seg') (pre := [Typed.fn_inc]) (fB := Typed.fn_sum)
    (post := [Typed.fn_main]) (fB' := RelEndptr.fnR) ok rfl rfl seg_sz seg_noEc
    Typed.chk (by decide) Typed.main_in rfl
    (by rw [seg_code]; exact RelEndptr.chkR) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) TE he hpre he.pc
    (fun Env => Typed.indirect TE he hpre Env)
    (fun Env => cand.box seg_code rfl rfl rfl rfl rfl (by decide) (by decide) rfl TE
      (Typed.callPre TE he hpre Env))
    (fun Env => cand.boxT seg_code rfl rfl rfl rfl rfl TE (Typed.callPre TE he hpre Env))

end RelTests.WalkToy.FinalEndptr

#print axioms RelTests.WalkToy.FinalEndptr.safe_equiv
