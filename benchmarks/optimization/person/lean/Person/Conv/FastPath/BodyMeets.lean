import Person.Generated.Typed.ConvBody
import Person.Conv.FinalImage
import NoCompiler.ISA.RV64.Typed.Checker.Soundness
import NoCompiler.ISA.RV64.Typed.Checker.Why
import Person.Conv.FastPath.BodyLemmas

/-! # The candidate body's typing against the final code

`nc_conv_body` and `nc_pair_dot` (0x10e2e0) and the fast requant (0x8dbf4) under the signature
the body calls it with, checked by the Lean typed checker against `cRcF` (the final image's
code): their `Meets`, for the candidate's termination. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Person.Conv.FastPath.BodyMeets
open NoCompiler NoCompiler.Typed NoCompiler.ISA.RV64.Typed

abbrev prog := Export.conv_body_rq_typed.prog

/-- The body's typing with the entailments its Lean check needs proved outside it
    (`Person.Conv.FastPath.BodyLemmas`, by `omega`). -/
def fB : Fn := Export.conv_body_rq_typed.fn_nc_conv_body.assuming Person.Conv.FastPath.BodyLemmas.lemmas

/-- Callees first: `nc_pair_dot`, the fast requant, then the body. -/
def progA : List Fn :=
  [Export.conv_body_rq_typed.fn_nc_pair_dot, Export.conv_body_rq_typed.fn__ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii, fB]

theorem check : Prog.check Person.Conv.FinalImage.cRcF [] progA = true := by native_decide

/-- The three functions meet their signatures in `cRcF`. -/
theorem meets (T : TokEnv) : ∀ e ∈ Prog.env [] progA, Meets Person.Conv.FinalImage.cRcF e.2.2 e.1 T e.2.1 :=
  Prog.check_sound progA [] (fun _ h => nomatch h) check

end Person.Conv.FastPath.BodyMeets
