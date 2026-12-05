import RelTests.WalkStartToy.Tab
import RelTests.WalkZoneToy.Typed
/-!
The type checker's facts for the Linux-entry toy's original image (`main`, `f` and `_start`): the
functions and signatures of `RelTests.WalkZoneToy.Typed` (same code at the same addresses),
checked again on this image (`chk`, `bools`), then `callPre` for every whole-program run from an
admitted start of `main` (`Rel.obs_of_main`).
-/
namespace RelTests.WalkStartToy.Typed
open NoCompiler NoCompiler.Typed NoCompiler.Rel NoCompiler.Rel.Walk

abbrev prog := RelTests.WalkZoneToy.Typed.prog
abbrev sig_main := RelTests.WalkZoneToy.Typed.sig_main
abbrev fn_main := RelTests.WalkZoneToy.Typed.fn_main
abbrev Dmain := RelTests.WalkZoneToy.Typed.Dmain
abbrev rets := RelTests.WalkZoneToy.Typed.rets
abbrev A (TE : TokEnv) := RelTests.WalkZoneToy.Typed.A TE

theorem chk : Prog.check RelTests.WalkStartToy.W [] prog = true := by decide +kernel

theorem bools : prog.all (fun f => noIndirect f RelTests.WalkStartToy.W &&
    retRowsOk f RelTests.WalkStartToy.W rets &&
    callSitesOk f RelTests.WalkStartToy.W rets RelTests.WalkZoneToy.Jt) = true := by
  decide +kernel

theorem meetsO (TE : TokEnv) : ∀ x ∈ Prog.env [] prog,
    MeetsO RelTests.WalkStartToy.W (A TE) RelTests.WalkZoneToy.Jt x.2.2 x.1 TE x.2.1 :=
  Prog.check_soundR prog [] bools (RelTests.WalkZoneToy.Typed.hB TE) (by simp) chk

/-- **callPre from the type checker.** -/
theorem callPre (TE : TokEnv) {s0 : State} {a : Val × TokFp} (he : Entry Dmain fn_main.entry s0)
    (hpre : (sig_main.spec TE).pre a s0) (Env : Walk.Env) :
    ∀ uE, CallIn Env RelTests.WalkStartToy.W s0 uE → uE.pc = RelTests.WalkZoneToy.eB →
      RelTests.WalkZoneToy.Typed.G TE uE := by
  rintro uE ⟨u, off, ru, live, hi, hx⟩ hpc
  have h := (obs_of_main (meetsO TE _ RelTests.WalkZoneToy.Typed.main_in) rfl he hpre
    (RelTests.WalkZoneToy.Typed.hA0 TE s0) Env u ru live).1 off uE hi hx
  rw [hpc] at h
  exact h.1 rfl

end RelTests.WalkStartToy.Typed
#print axioms RelTests.WalkStartToy.Typed.callPre
