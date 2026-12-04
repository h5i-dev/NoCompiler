import RelTests.DeploymentFixtures
import TypedTests.Frame
import NoCompiler.Rel.Main

/-! Exercise the ordinary checker on a real callee reached from the
deployment-constructed start state, using the linked JAL and ELF bytes. -/
namespace NoCompiler.Deployment.Fixtures
open Typed

private def linkedCode : Code :=
  ⟨0x1000e8, #[0x00c000ef, 0x05d00893, 0x00000073] ++ TypedTests.Frame.code.words⟩

private def frame : Fn := { TypedTests.Frame.fn with entry := 0x1000f4 }
private def frameDom : Dom := [(frame.entry, 4 * frame.size)]
private theorem checked : frame.check linkedCode = true := by decide +kernel
private theorem imageOK : codeCheck rvBss linkedCode = true := by decide +kernel

private def frameCert : Rel.Cert := { outs := [10], zone := 32, search := false }
private theorem relationalChecked :
    Rel.check linkedCode frameDom frame.entry linkedCode frameDom frame.entry frameCert = true :=
  by decide +kernel

set_option maxRecDepth 32000 in
theorem checkedFrameFromStart (T : TokEnv) (input : Linux.Input) (w : LinuxRV64.Choice)
    (legal : (LinuxRV64.target testPolicy rvBss).legal input w) :
    ∃ entry, HwRun [(0x1000e8, 4)] (LinuxRV64.initial rvBss input w) entry ∧
      (∀ t, HwRun frameDom entry t → Final frameDom t →
        (frame.sig.spec T).Done (fun _ => 0, fun _ => ∅) entry t) ∧
      (∀ l r, Rel.Run linkedCode frameDom entry l → Rel.Run linkedCode frameDom entry r →
        frameCert.obs.Eq entry l r) := by
  let s := LinuxRV64.initial rvBss input w
  let entry := (s.setReg Reg.ra 0x1000ec).setPc frame.entry
  let params : Val × TokFp := (fun _ => 0, fun _ => ∅)
  let spec := frame.sig.spec T
  have loaded : linkedCode.Loaded s.mem :=
    codeCheck_loaded imageOK (Linux.initialBacking input w.toLayout)
  have pc : s.pc = 0x1000e8 := rfl
  have call : Step linkedCode (spec.perm params entry) s entry := by
    refine Step.exec (s := s) (i := .jal Reg.ra 12) rfl ?_ trivial ?_
    · rw [pc]
      decide +kernel
    · simp [exec, pc, jumpTo]
      exact ⟨by decide, rfl⟩
  have entryAt : Entry frameDom frame.entry entry := by
    refine ⟨rfl,rfl,?_,?_,legal.2.spAligned⟩
    · change ¬ frameDom.mem 0x1000ec
      decide +kernel
    · change aligned (0x1000ec : Word) 4
      decide
  have headroom := legal.2.stackReserve
  have spBound : 32 ≤ (entry.reg Reg.sp).toNat := by
    change 32 ≤ w.sp.toNat
    change w.stackLo + 128 ≤ w.sp.toNat at headroom
    omega
  have pre : spec.pre params entry := by
    simp [spec, Sig.spec, frame, TypedTests.Frame.fn, TypedTests.Frame.sig, Sig.Pre,
      Sig.RegsHave, Sig.entryCaps, Separated, Constr.holds, Constr.eval, spBound]
  have fits : Linux.GrantFits rvBss w.toLayout (spec.perm params entry) := by
    change Linux.GrantFits rvBss w.toLayout ⟨[], [⟨w.sp - 32,32⟩]⟩
    exact Linux.reservedStackGrantFits legal.2 32 (by decide)
  have maps : ∀ x, linkedCode.mem x → (LinuxRV64.pages rvBss w).exec x := by
    intro x hx
    have good := codeCheck_exec imageOK hx
    simp only [Elf.execByte, Bool.and_eq_true] at good
    simp [LinuxRV64.pages, Linux.pageExec, good.1]
  have protectedCode := RV64.Pages.protect maps
    ⟨fun _ h => fits.pageReadable h, fun _ h => fits.pageWritable h⟩
  have meets : Meets linkedCode frameDom frame.entry T frame.sig :=
    Fn.check_sound_leaf frame linkedCode T checked rfl
  refine ⟨entry, .step (by change Dom.mem [(0x1000e8, 4)] s.pc; rw [pc]; decide)
    (call.toHw loaded (codeCheck_aligned imageOK)) .refl,
    (meets.hw params entry entryAt pre loaded protectedCode (codeCheck_aligned imageOK)).2.1, ?_⟩
  intro l r left right
  have relEntry : Rel.RelEntry frameDom frameDom entry :=
    ⟨entryAt.live, entryAt.ret, entryAt.ret, entryAt.retAligned⟩
  have certPre : frameCert.Pre entry := by simp [Rel.Cert.Pre, frameCert]
  exact Rel.check_sound relationalChecked (by decide) entry l r rfl relEntry certPre left right

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
example (T : TokEnv) :
    ∃ entry, HwRun [(0x1000e8, 4)]
      (LinuxRV64.initial rvBss sample ⟨lowerStack rvBss, fun _ => 0⟩) entry ∧
      (∀ t, HwRun frameDom entry t → Final frameDom t →
        (frame.sig.spec T).Done (fun _ => 0, fun _ => ∅) entry t) ∧
      (∀ l r, Rel.Run linkedCode frameDom entry l → Rel.Run linkedCode frameDom entry r →
        frameCert.obs.Eq entry l r) := by
  let w : LinuxRV64.Choice := ⟨lowerStack rvBss, fun _ => 0⟩
  refine checkedFrameFromStart T sample w ⟨rfl, ?_⟩
  constructor
  all_goals first
    | intro seg member
      have headers : rvBss.segments = [⟨0x100000,0,272,272,5⟩,
          ⟨0x101000,0x1000,1,16,6⟩, ⟨0x103128,0x1128,0,17,6⟩] := rfl
      rw [headers] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide +kernel
    | decide +kernel
    | simp [sample]
    | intro pair member
      exact List.mem_append_right _ member

end NoCompiler.Deployment.Fixtures
