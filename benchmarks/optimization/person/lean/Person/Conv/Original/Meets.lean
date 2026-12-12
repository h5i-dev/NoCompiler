import Person.Generated.Typed.ConvOriginal
import Person.Conv.Original.Lemmas
import Person.Requant.Defs
import Person.Conv.FinalImage
import Person.Conv.Compose
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The original conv's typing at its address (with requant under conv's contract for it)

The typed checker's program `[requant, conv]` over `cLc`: requant's original typing
(`fn_rq`) under the signature conv's typing assumes of it (`sig_mbqm`), then conv's
(`fn_conv_orig`, exported at `0x8d3e8` from the object linked there). `Prog.check_sound_closed`
turns the check into `Meets` for both. -/

namespace Person.Conv.Original.Meets
open NoCompiler NoCompiler.Machine NoCompiler.Typed NoCompiler.ISA.RV64.Typed NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)

/-- conv's own words (the linked `.text`). -/
def codeC : Code := ⟨0x8d3e8#64, Person.Conv.FinalImage.cLc.words.extract 0 487⟩

/-- conv's typing with the entailments its Lean check needs proved outside it
    (`Person.Conv.Original.Lemmas`: Lean's search does not find them among all the point's facts). -/
def fA : Fn := Export.conv_orig_rq_typed.fn_conv_orig.assuming Person.Conv.Original.Lemmas.lemmas

/-- Callee first: requant (`mbqm`, as conv's typing calls it), then conv. -/
def prog : List Fn := [Export.conv_orig_rq_typed.fn_mbqm, fA]

theorem check : Prog.check Person.Conv.FinalImage.cLc [] prog = true := by native_decide

/-- Both functions meet their signatures in `cLc` (each over its domain with its callees). -/
theorem meets (T : TokEnv) : ∀ e ∈ Prog.env [] prog, Meets Person.Conv.FinalImage.cLc e.2.2 e.1 T e.2.1 :=
  Prog.check_sound prog [] (fun _ h => nomatch h) check


/-- A finished run in `D` of a code is one of any code agreeing with it on `D`, and one in any
    larger domain `D'` when it ends outside `D'`. -/
theorem exec_move {c c' : Code} {P : Perm} {D D' : Dom} {Q : State → Prop}
    (hag : ∀ u, inDom D u → c.instr u.pc = c'.instr u.pc)
    (hsub : ∀ u, inDom D u → inDom D' u)
    (hout : ∀ u, ¬ inDom D u → Q u → ¬ inDom D' u) {s : State}
    (h : Core.Exec (Step c P) (inDom D) Q s) : Core.Exec (Step c' P) (inDom D') Q s := by
  unfold Core.Exec at *
  induction h with
  | done hq => exact .done ⟨hout _ hq.1 hq.2, hq.2⟩
  | step hd hex _ ih =>
    obtain ⟨s1, h1⟩ := hex
    exact .step (hsub _ hd) ⟨s1, Person.Conv.Compose.step_code (hag _ hd) h1⟩
      (fun s' st => ih s' (Person.Conv.Compose.step_code (hag _ hd).symm st))

end Person.Conv.Original.Meets
