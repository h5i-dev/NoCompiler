import RelTests.WalkToy.E2EAlt
import NoCompiler.Rel.WalkSafe
/-
The toy with candidate `B′` (`CandAlt.lean`): memory safety and total equivalence in one theorem
(`Walk.safe_equiv_set`). One-time: `Ctx.ok`, the original's whole-program typed check
`Typed.chk`, `Typed.callPre`/`Typed.indirect`. Per candidate: `B′`'s typed check on its own code
(`RelAlt.chkR`), its words, its box (`CandAlt.cand`). Nothing about the unchanged code is
re-checked.
-/
namespace RelTests.WalkToy.FinalAlt
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk RelTests.WalkToy
open RelTests.WalkToy.CandAlt (seg' seg_sz seg_code seg_noEc cand)

/-- **Safe(C[B′]) ∧ Equiv(C[B], C[B′])** from every admitted start of `main`. -/
theorem safe_equiv (TE : Typed.TokEnv) {s0 : State} {a : Typed.Val × Typed.TokFp}
    (he : Entry Typed.Dmain Typed.fn_main.entry s0) (hpre : (Typed.sig_main.spec TE).pre a s0) :
    Typed.Meets E2EAlt.W' Typed.Dmain Typed.fn_main.entry TE Typed.sig_main ∧
    SafeFrom E2EAlt.W' ((Typed.sig_main.spec TE).perm a s0) s0 ∧
    ∀ (Env : Walk.Env) {l : State}, Core.Run (StepE Env W Perm.top) Live s0 l →
      ∃ r, Core.Run (StepE Env E2EAlt.W' Perm.top) Live s0 r ∧ l.exit = r.exit ∧ l.trace = r.trace :=
  safe_equiv_set (s' := seg') (pre := [Typed.fn_inc]) (fB := Typed.fn_sum)
    (post := [Typed.fn_main]) (fB' := RelAlt.fnR) ok rfl rfl seg_sz seg_noEc
    Typed.chk (by decide) Typed.main_in rfl
    (by rw [seg_code]; exact RelAlt.chkR) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) TE he hpre he.pc
    (fun Env => Typed.indirect TE he hpre Env)
    (fun Env => cand.box seg_code rfl rfl rfl rfl rfl (by decide) (by decide) rfl TE
      (Typed.callPre TE he hpre Env))
    (fun Env => cand.boxT seg_code rfl rfl rfl rfl rfl TE (Typed.callPre TE he hpre Env))

end RelTests.WalkToy.FinalAlt

#print axioms RelTests.WalkToy.FinalAlt.safe_equiv
