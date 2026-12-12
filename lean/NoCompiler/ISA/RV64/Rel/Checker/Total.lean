import NoCompiler.ISA.RV64.Rel.Checker.Soundness
import NoCompiler.ISA.RV64.Rel.Progress

/-!
# Total equivalence of loop-free RV64 code by the path checker

`checkV` proves partial equivalence: two finished runs agree. For loop-free code (no cut points)
the same exploration, with each instruction's progress conditions proved under the path
(`Gen.exploreP`, `NoCompiler.ISA.RV64.Rel.Lowered.need`), shows that the runs exist: every path reaches a return or an
exit address outside the region (`Cert.exits`), with a step at every instruction on the way
(aligned addresses and jump targets, no trap).

`runsV`: the run of one side exists. `total_of_checkV`: both runs exist and are observably equal.
The use: a hot patch's guard, whose false branch must reach the fallback (`Cert.exits`) with
the caller's registers and memory (Person `ConvGuard.guard_false`).
-/
namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel

/-- The explorer's configuration for one side with no cut points. -/
def cfgRun (dec : Path → Tm → Option Bool) (X : Cert) (c : Code) (D : Dom) : Gen.Cfg Code Dom :=
  ⟨c, D, NoCompiler.ISA.RV64.Rel.Lowered.isa.inDom, [], dec, resolveP dec, [], X.exits, []⟩

/-- The side's run from `e` exists, under the certificate's entry facts: exits outside `D`, and
    the exploration with progress conditions and no cut points succeeds. -/
def runsWith (dec : Path → Tm → Option Bool) (c : Code) (D : Dom) (e : Word) (X : Cert) : Bool :=
  X.exits.all (fun p => !NoCompiler.ISA.RV64.Rel.Lowered.isa.inDom D p) &&
    (Gen.exploreP NoCompiler.ISA.RV64.Rel.Lowered.isa NoCompiler.ISA.RV64.Rel.Lowered.need (cfgRun (decLem X.lemmas dec) X c D) X.fuel []
      (entrySide e) (factsPath X.pre)).isSome

/-- `runsWith` with `checkV`'s decision procedure. -/
def runsV (c : Code) (D : Dom) (e : Word) (X : Cert) : Bool :=
  runsWith (decArithWith (refutesV X.table)) c D e X

theorem progressTrace (tr : List Event) :
    Gen.Progress (traceMach tr) NoCompiler.ISA.RV64.Rel.Lowered.isa NoCompiler.ISA.RV64.Rel.Lowered.need :=
  fun c ρ σ s p hr hp hn =>
    NoCompiler.ISA.RV64.Rel.Lowered.progress c ρ σ s p ((NoCompiler.ISA.RV64.Rel.Gen.rep_withInvariant).1 hr).1 hp hn

theorem run_of_gen {tr : List Event} {c : Code} {D : Dom} {s s' : State}
    (h : Core.Run ((traceMach tr).step c) ((traceMach tr).inD D) s s') : Run c D s s' := by
  induction h with
  | done hf => exact .done (not_inD_iff_final.mp hf)
  | step hd hs _ ih => exact .step hd.1 hs ih

theorem runsWith_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {c : Code} {D : Dom}
    {e : Word} {X : Cert} (h : runsWith dec c D e X = true) {s : State} (hpc : s.pc = e)
    (hlive : s.exit = none) (hret : ¬ D.mem (s.reg Reg.ra)) (hra : aligned (s.reg Reg.ra) 4)
    (hpre : X.Pre s) : ∃ l, Run c D s l := by
  simp only [runsWith, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨hexits, outs, hx⟩ := h
  let M := traceMach s.trace
  have hd := decLem_sound (ls := X.lemmas) hdec
  have rep : Gen.Rep M NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (entryEnv s) (entrySide e) s :=
    ⟨hpc, hlive, fun r hr => by simp [M, traceMach, NoCompiler.ISA.RV64.Rel.Gen.withInvariant, NoCompiler.ISA.RV64.Rel.Lowered.mach,
        entryEnv, entrySide, Gen.get],
      fun _ hk => absurd hk (Nat.not_lt_zero _), rfl, trivial, rfl⟩
  have e1 : (entryEnv s).w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra = s.reg Reg.ra := rfl
  obtain ⟨_, _, _, u, _, run⟩ :=
    Gen.exploreP_run (M := M) (traceSym s.trace) (progressTrace s.trace)
      (cfgRun (decLem X.lemmas dec) X c D) rfl hd (resolveP_ld hd) (by rw [e1]; exact hra) rfl
      (by simp [cfgRun]) hexits (by rw [e1]; exact hret) hx rep (factsPath_holds hpre) rfl
  exact ⟨u, run_of_gen run⟩

/-- `runsWith_sound` with the end: one of the exploration's ends (its side and path) represents
    the run's last state. -/
theorem runsWith_end {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {c : Code} {D : Dom}
    {e : Word} {X : Cert} {outs : List (Side × Path)}
    (hx : Gen.exploreP NoCompiler.ISA.RV64.Rel.Lowered.isa NoCompiler.ISA.RV64.Rel.Lowered.need (cfgRun (decLem X.lemmas dec) X c D) X.fuel []
      (entrySide e) (factsPath X.pre) = some outs)
    (hexits : X.exits.all (fun p => !NoCompiler.ISA.RV64.Rel.Lowered.isa.inDom D p) = true) {s : State} (hpc : s.pc = e)
    (hlive : s.exit = none) (hret : ¬ D.mem (s.reg Reg.ra)) (hra : aligned (s.reg Reg.ra) 4)
    (hpre : X.Pre s) :
    ∃ o ∈ outs, o.2.Holds (entryEnv s) ∧ ∃ l, Gen.Rep (traceMach s.trace) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra
      (entryEnv s) o.1 l ∧ Run c D s l := by
  let M := traceMach s.trace
  have hd := decLem_sound (ls := X.lemmas) hdec
  have rep : Gen.Rep M NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (entryEnv s) (entrySide e) s :=
    ⟨hpc, hlive, fun r hr => by simp [M, traceMach, NoCompiler.ISA.RV64.Rel.Gen.withInvariant, NoCompiler.ISA.RV64.Rel.Lowered.mach,
        entryEnv, entrySide, Gen.get],
      fun _ hk => absurd hk (Nat.not_lt_zero _), rfl, trivial, rfl⟩
  have e1 : (entryEnv s).w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra = s.reg Reg.ra := rfl
  obtain ⟨o, ho, hp, u, hru, run⟩ :=
    Gen.exploreP_run (M := M) (traceSym s.trace) (progressTrace s.trace)
      (cfgRun (decLem X.lemmas dec) X c D) rfl hd (resolveP_ld hd) (by rw [e1]; exact hra) rfl
      (by simp [cfgRun]) hexits (by rw [e1]; exact hret) hx rep (factsPath_holds hpre) rfl
  exact ⟨o, ho, hp, u, hru, run_of_gen run⟩

theorem runsV_sound {c : Code} {D : Dom} {e : Word} {X : Cert} (h : runsV c D e X = true)
    (ht : TableOk X.table) {s : State} (hpc : s.pc = e) (hlive : s.exit = none)
    (hret : ¬ D.mem (s.reg Reg.ra)) (hra : aligned (s.reg Reg.ra) 4) (hpre : X.Pre s) :
    ∃ l, Run c D s l :=
  runsWith_sound (decArithWith_sound (refutesV_sound ht)) h hpc hlive hret hra hpre

/-- **Total equivalence of loop-free code.** The path checker accepts, and both sides' runs
    exist (`runsV`): from an entry state, both runs finish and are observably equal. -/
theorem total_of_checkV {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (hck : checkV cL DL eL cR DR eR X = true) (hL : runsV cL DL eL X = true)
    (hR : runsV cR DR eR X = true) (ht : TableOk X.table) (hu : X.noUni = true)
    {s : State} (hpc : s.pc = eL) (hent : RelEntry DL DR s) (hpre : X.Pre s) :
    ∃ l r, Run cL DL s l ∧ Run cR DR (s.setPc eR) r ∧ X.obs.Eq s l r := by
  obtain ⟨l, runL⟩ := runsV_sound hL ht hpc hent.live hent.retL hent.retAligned hpre
  obtain ⟨r, runR⟩ := runsV_sound hR ht (s := s.setPc eR) rfl hent.live hent.retR
    hent.retAligned hpre
  exact ⟨l, r, runL, runR,
    (checkV_soundU hck ht).noUni hu s l r hpc hent hpre runL runR⟩

end NoCompiler.ISA.RV64.Rel
