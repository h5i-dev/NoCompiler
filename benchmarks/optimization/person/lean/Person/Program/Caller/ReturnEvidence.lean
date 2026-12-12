import Person.Conv.FinalImage
import Person.Generated.HotPatch.ScansRequant
import Person.Generated.HotPatch.Scans
import NoCompiler.Deployment.RV64.Liveness.DeadScanO
import NoCompiler.Deployment.RV64.OutOfPlace.Basic
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# The convolution return observation in the one-shot image

The strict map requires agreement on `a1` at the ConvEval continuation.
The dispatcher overwrites `a1` when ConvEval returns to its graph callback site.
The existing dynamic-jump coverage condition alone does not establish that
target, since it also accepts a target that reads the old value of `a1`.
These checks concern the exact original and final image fetches.
-/

namespace Person.Program.Caller.ReturnEvidence
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64
open Person.Generated.HotPatch.ScansRequant (K)
abbrev Kdead := Person.Generated.HotPatch.Scans.K

set_option maxRecDepth 10000

theorem strict_observes_a1 : vAt K 0x8be18 (some 11) = true := by decide +kernel
theorem scanned_claims_dead : vAt Kdead 0x8be18 (some 11) = false := by decide +kernel

private def continuationWords : List (Word × BitVec 32) := [
  (0x8be18, 0x00000b13), (0x8be1c, 0x000b0513),
  (0x8be20, 0x13813083), (0x8be24, 0x13013403),
  (0x8be28, 0x12813483), (0x8be2c, 0x12013903),
  (0x8be30, 0x11813983), (0x8be34, 0x11013a03),
  (0x8be38, 0x10813a83), (0x8be3c, 0x10013b03),
  (0x8be40, 0x0f813b83), (0x8be44, 0x14010113),
  (0x8be48, 0x00008067), (0x89f44, 0x01843583),
  (0x8f470, 0x00b5053b)]

private theorem left_words :
    continuationWords.all (fun p => decide
      (NoCompiler.Deployment.RV64.Elf.fetchG Person.Program.Original.getL 0x8341c p.1 = some (.ordinary, p.2))) = true := by
  decide +kernel

private theorem word_original (p : Word × BitVec 32) (member : p ∈ continuationWords) :
    Person.Program.Original.imgL.fetch p.1 = some (.ordinary, p.2) := by
  rw [Person.Program.Original.fetchL]
  exact of_decide_eq_true (List.all_eq_true.mp left_words p member)

private theorem word_final (p : Word × BitVec 32) (member : p ∈ continuationWords) :
    Person.ConvHot.imgR.fetch p.1 = some (.ordinary, p.2) := by
  rw [← Person.ConvHot.hfetch p.1]
  · exact word_original p member
  · have check : continuationWords.all (fun p => decide (¬ Person.ConvHot.Dc.mem p.1)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check p member)
  · have check : continuationWords.all (fun p => decide (¬ Person.ConvHot.Dq.mem p.1)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check p member)

theorem original_ret_word : Person.Program.Original.imgL.fetch 0x8be48 = some (.ordinary, 0x00008067) :=
  word_original (0x8be48, 0x00008067) (by decide +kernel)

theorem final_dispatcher_overwrites_a1 :
    Person.ConvHot.imgR.fetch 0x89f44 = some (.ordinary, 0x01843583) ∧
    decode 0x01843583#32 = some (.load .ld 11 8 0x018) :=
  ⟨word_final (0x89f44, 0x01843583) (by decide +kernel), rfl⟩

theorem final_other_target_reads_a1 :
    Person.ConvHot.imgR.fetch 0x8f470 = some (.ordinary, 0x00b5053b) ∧
    decode 0x00b5053b#32 = some (.rwop .addw 10 10 11) :=
  ⟨word_final (0x8f470, 0x00b5053b) (by decide +kernel), rfl⟩

private def liveMask (xs : List Reg) : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool :=
  fun r => match r with | none => true | some x => !xs.contains x

private abbrev retWord : Option (NoCompiler.ISA.RV64.Mixed.Width × BitVec 32) := some (.ordinary, 0x00008067)

private def coverage (source target : List Reg) : Bool :=
  vLe (liveMask target)
    (postV (fun _ => retWord) [(0x8be48, source)] 0x8be48)

private theorem coverage_eq
    (F : Word → Option (NoCompiler.ISA.RV64.Mixed.Width × BitVec 32)) (M : DeadMap)
    {source target : List Reg} (hf : F 0x8be48 = retWord)
    (hsrc : M.lookup 0x8be48 = some source) (hdst : M.lookup 0x8f470 = some target) :
    vLe (vAt M 0x8f470) (postV F M 0x8be48) = coverage source target := by
  unfold coverage postV postAt vAt liveMask
  rw [hf, hsrc, hdst]
  rfl

private def calleeDead : List Reg := [5, 6, 7, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]
private def relaxedCalleeDead : List Reg := [5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

theorem strict_jump_allows_target :
    vLe (vAt K 0x8f470) (postV Person.Program.Original.imgL.fetch K 0x8be48) = true := by
  have hSrc : K.lookup 0x8be48 = some calleeDead := by decide +kernel
  have hDst : K.lookup 0x8f470 = some calleeDead := by decide +kernel
  have solved : coverage calleeDead calleeDead = true := by decide +kernel
  exact (coverage_eq _ _ original_ret_word hSrc hDst).trans solved

theorem relaxed_jump_rejects_target :
    vLe (vAt Kdead 0x8f470) (postV Person.Program.Original.imgL.fetch Kdead 0x8be48) = false := by
  have hSrc : Kdead.lookup 0x8be48 = some relaxedCalleeDead := by decide +kernel
  have hDst : Kdead.lookup 0x8f470 = some calleeDead := by decide +kernel
  have solved : coverage relaxedCalleeDead calleeDead = false := by decide +kernel
  exact (coverage_eq _ _ original_ret_word hSrc hDst).trans solved

#print axioms strict_observes_a1
#print axioms final_dispatcher_overwrites_a1
#print axioms final_other_target_reads_a1
#print axioms strict_jump_allows_target
#print axioms relaxed_jump_rejects_target

open Person.ConvHot (Drc imgR)
open Person.Program.Original (imgL)
open Person.Generated.HotPatch.ScansRequant (K)

set_option maxRecDepth 30000 in
/-- Lift a checked a1 mismatch at ConvEval's continuation to the original and
final mixed images under the strict return observation. -/
theorem no_match_of_return_mismatch (E : NoCompiler.ISA.RV64.Rel.Replacement.Context.SysEnv) (shell : NoCompiler.ISA.RV64.Mixed.State) (Z : Word → Prop)
    {s aL bR : State}
    (left : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cLc) (inDom Drc) s aL)
    (right : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cRcF) (inDom Drc) s bR)
    (exit : aL.exit = none) (pc : aL.pc = 0x8be18#64) (different : aL.reg 11 ≠ bR.reg 11) :
    ∃ a, Core.Run (stepM E imgL) (inP Drc) { shell with integer := s } a ∧
      ¬ ∃ b, Core.Run (stepM E imgR) (inP Drc) { shell with integer := s } b ∧
        AgV (vSt K a) Z a b := by
  let a := { shell with integer := aL }
  let b := { shell with integer := bR }
  have runL : Core.Run (stepM E imgL) (inP Drc) { shell with integer := s } a :=
    run_lift Person.Conv.FinalImage.bindL shell left
  have runR : Core.Run (stepM E imgR) (inP Drc) { shell with integer := s } b :=
    run_lift Person.Conv.FinalImage.bindR shell right
  refine ⟨a, runL, ?_⟩
  rintro ⟨t, tail, agree⟩
  have eq := NoCompiler.Deployment.RV64.OutOfPlace.run_det (stepM_det E imgR (inP Drc)) tail runR
  subst t
  have observed : vSt K a (some 11) = true := by
    unfold vSt
    have liveAt : a.integer.exit = none := exit
    have returnAt : a.integer.pc = 0x8be18#64 := pc
    rw [ite_eq_left liveAt, returnAt]
    exact strict_observes_a1
  have same := agree.reg (some 11) observed
  exact different same

#print axioms no_match_of_return_mismatch

/-- A strict fast-equivalence proof must rule out reachability of any guarded
entry with these mismatching returns. This conclusion uses the final mixed images. -/
theorem not_reached_of_return_mismatch
    {E : NoCompiler.ISA.RV64.Rel.Replacement.Context.SysEnv} {initial shell : NoCompiler.ISA.RV64.Mixed.State}
    {Z : Word → Prop} {S : StackMap} {Pr : (Word → Prop) → State → Prop}
    (fast : Person.ConvHot.FastEquiv E imgL imgR fullDom initial Z K S Pr)
    {s aL bR : State} (entry : Entry Person.ConvHot.Dc Person.ConvHot.ec s)
    (pre : Pr Z s) (guard : Person.ConvGuard.Guard s)
    (left : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cLc) (inDom Drc) s aL)
    (right : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cRcF) (inDom Drc) s bR)
    (exit : aL.exit = none) (pc : aL.pc = 0x8be18#64) (different : aL.reg 11 ≠ bR.reg 11) :
    ¬ ReachedM E imgL fullDom initial { shell with integer := s } := by
  intro reached
  obtain ⟨a, run, noMatch⟩ :=
    no_match_of_return_mismatch E shell (fun _ => True) left right exit pc different
  obtain ⟨b, candidate, agrees⟩ :=
    fast _ _ reached entry pre guard ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ a run
  exact noMatch ⟨b, candidate, agV_monoZ (fun _ _ => trivial) agrees⟩

#print axioms not_reached_of_return_mismatch

/-- The mixed model constrains responses to read, write and exit. At another
syscall, a hardware-only prefix can be extended to any integer state. -/
theorem reach_after_unmodeled_syscall
    {initial atCall : NoCompiler.ISA.RV64.Mixed.State} {destination : State}
    (prefixSteps : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top) (inP fullDom) initial atCall)
    (fetched : imgL.fetch atCall.integer.pc = some (.ordinary, 0x00000073))
    (running : atCall.integer.exit = none)
    (unmodeled : ¬ ∃ next, Sys atCall.integer next) :
    ∃ E : NoCompiler.ISA.RV64.Rel.Replacement.Context.SysEnv,
      ReachedM E imgL fullDom initial { atCall with integer := destination } := by
  classical
  let answer (s : State) : State :=
    if s = atCall.integer then destination
    else if h : ∃ t, Sys s t then Classical.choose h else s
  let E : NoCompiler.ISA.RV64.Rel.Replacement.Context.SysEnv := {
    next := answer
    valid := by
      intro s h
      have other : s ≠ atCall.integer := fun eq => unmodeled (eq ▸ h)
      simpa only [answer, ite_eq_right other, dite_eq_left h] using Classical.choose_spec h }
  have lift {s t} (walk : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top) (inP fullDom) s t) :
      Core.Steps (stepM E imgL) (inP fullDom) s t := by
    induction walk with
    | refl => exact .refl _
    | step hd hs _ ih => exact .step hd (stepM_of_step hs) ih
  have walk := lift prefixSteps
  have next : E.next atCall.integer = destination := by
    simp [E, answer]
  exact ⟨E, walk.trans (.step ⟨fullDom_mem _, running⟩
    (.inr ⟨fetched, running, by rw [next]⟩) (.refl _))⟩

#print axioms reach_after_unmodeled_syscall

end Person.Program.Caller.ReturnEvidence
