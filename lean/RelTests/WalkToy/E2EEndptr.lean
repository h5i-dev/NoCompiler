import RelTests.WalkToy.CandEndptr
/-
The toy with candidate `B′` (`CandEndptr.lean`), connected to the one-time facts of the original
program (`Ctx.ok`, `Typed.callPre`, imported as `.olean`).
-/
namespace RelTests.WalkToy.E2EEndptr
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk RelTests.WalkToy
open RelTests.WalkToy.CandEndptr (seg' seg_sz seg_code seg_noEc cand)

/-- The candidate's whole image: the original with `sum` replaced. -/
def W' : Code := image 0x110f4#64 (segs.set 2 seg')

/-- **Whole program, partial**: every finished run of the original and of the candidate from an
    admitted start of `main` end alike, in every common environment. -/
theorem e2e (Env : Walk.Env) (TE : Typed.TokEnv) {s0 : State} {a : Typed.Val × Typed.TokFp}
    (he : Entry Typed.Dmain Typed.fn_main.entry s0) (hpre : (Typed.sig_main.spec TE).pre a s0)
    {l r : State} (runL : Core.Run (StepE Env W Perm.top) Live s0 l)
    (runR : Core.Run (StepE Env W' Perm.top) Live s0 r) : l.exit = r.exit ∧ l.trace = r.trace :=
  walk_set (s' := seg') ok rfl rfl seg_sz he.pc (Typed.indirect TE he hpre Env) (cand.box seg_code rfl rfl rfl rfl rfl (by decide) (by decide) rfl TE (Typed.callPre TE he hpre Env)) runL runR

/-- **Whole program: the original finishes ⇒ the candidate finishes alike.** -/
theorem e2e_total (Env : Walk.Env) (TE : Typed.TokEnv) {s0 : State} {a : Typed.Val × Typed.TokFp}
    (he : Entry Typed.Dmain Typed.fn_main.entry s0) (hpre : (Typed.sig_main.spec TE).pre a s0)
    {l : State} (runL : Core.Run (StepE Env W Perm.top) Live s0 l) :
    ∃ r, Core.Run (StepE Env W' Perm.top) Live s0 r ∧ l.exit = r.exit ∧ l.trace = r.trace :=
  walk_total_set (s' := seg') ok rfl rfl seg_sz seg_noEc he.pc (Typed.indirect TE he hpre Env)
    (cand.box seg_code rfl rfl rfl rfl rfl (by decide) (by decide) rfl TE (Typed.callPre TE he hpre Env)) (cand.boxT seg_code rfl rfl rfl rfl rfl TE (Typed.callPre TE he hpre Env))
    runL

end RelTests.WalkToy.E2EEndptr

#print axioms RelTests.WalkToy.E2EEndptr.e2e
#print axioms RelTests.WalkToy.E2EEndptr.e2e_total
