import Person.Conv.Original.Meets
import Person.Program.Replacement.Hot
import NoCompiler.Deployment.Link.RegionSlice
import NoCompiler.ISA.RV64.Rel.Composition.CallProof
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The original conv's runs in the hot region, from its typing

`Meets` for conv (`Person.Conv.Original.Meets.meets`) over its domain `DmC` (conv and requant) gives, from an
entry of the hot region `Drc` with conv's precondition, a run in `Drc` that ends where the
signature says: back at `ra`, `sp` and the callee-saved registers as at the entry (`Done`). -/

namespace Person.Conv.Original.Exit
open NoCompiler NoCompiler.Machine NoCompiler.Typed NoCompiler.ISA.RV64.Typed NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)
open Person.ConvHot (Drc ec)

abbrev σL : Sig := Person.Conv.FinalImage.σL
abbrev cLc : Code := Person.Conv.FinalImage.cLc

/-- conv's domain in its typing: its words and requant's. -/
def DmC : Dom :=
  Person.Conv.Original.Meets.fA.domIn
    [(Export.conv_orig_rq_typed.fn_mbqm.entry, Export.conv_orig_rq_typed.fn_mbqm.sig,
      Export.conv_orig_rq_typed.fn_mbqm.domIn [])]

theorem meetsC (T : TokEnv) : Meets cLc DmC ec T σL :=
  Person.Conv.Original.Meets.meets T _ (by
    simp only [Person.Conv.Original.Meets.prog, Prog.env, List.mem_cons]; exact .inl rfl)

theorem sub : DmC.sub Drc := Dom.sub_of_subB (by native_decide)

/-- From an entry of the hot region with conv's precondition, every run ends in `Done`. -/
theorem execDone (T : TokEnv) {a} {l : State} (he : Entry Drc ec l) (hp : (σL.spec T).pre a l) :
    Core.Exec (Step cLc ((σL.spec T).perm a l)) (inDom Drc) ((σL.spec T).Done a l) l := by
  have heC : Entry DmC ec l := ⟨he.pc, he.live, fun h => he.ret (sub _ h), he.retAligned, he.sp⟩
  have h := exec_iff_core_live.mp (meetsC T a l heC hp)
  refine Person.Conv.Original.Meets.exec_move (fun _ _ => rfl) (fun u hu => ⟨sub _ hu.1, hu.2⟩) ?_ h
  intro u _ hq hin
  rcases hq with ⟨_, hpc, _⟩ | ⟨hx, _⟩
  · exact he.ret (hpc ▸ hin.1)
  · exact hx hin.2

/-- The same under any permission (the runs of `stepOf`). -/
theorem execDoneTop (T : TokEnv) {a} {l : State} (he : Entry Drc ec l) (hp : (σL.spec T).pre a l) :
    Core.Exec (stepOf cLc) (inDom Drc) ((σL.spec T).Done a l) l :=
  (execDone T he hp).lift (fun _ h => h) (fun _ _ h => h.mono (Perm.le_top _))
    (fun _ _ _ ⟨_, h1⟩ h' => h1.restrict h')

/-- Every run in `Drc` from such an entry ends in `Done`. -/
theorem run_done (T : TokEnv) {a} {l l' : State} (he : Entry Drc ec l) (hp : (σL.spec T).pre a l)
    (run : Core.Run (stepOf cLc) (inDom Drc) l l') : (σL.spec T).Done a l l' :=
  Core.Exec.run_all (fun _ _ _ h1 h' => h1.restrict h') (execDoneTop T he hp) l' run

end Person.Conv.Original.Exit
