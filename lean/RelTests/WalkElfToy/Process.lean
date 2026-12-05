import RelTests.WalkElfToy.Conn0
import NoCompiler.Rel.WalkProcess
/-!
The ELF walk toy on the **Linux process machine** (`RV64Mixed.ProcessStep`, mixed-width fetch,
floating-point registers): the process images are the executables' `.text` bytes (file offset
0x104, 56 bytes at 0x11104), bound to the ELFs by `mixedCodeCheck` (loaded and executable), and
every instruction of the walker's images is the same ordinary integer instruction there
(`matchSeg`). The original's 32-bit paths never get stuck (the type checker's `Reach` for
`main`), so its process runs are 32-bit runs (`run_down`); the candidate's 32-bit run is a
process run (`run_up`).
-/
namespace RelTests.WalkElfToy.Process
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.Walk NoCompiler.Typed
open NoCompiler.Rel.RV64Mixed (Image)

/-- What the original process executes: the original ELF's `.text`. -/
def IL : Image := ⟨0x11104#64, (origBytes.extract 0x104 0x13c).data.map (fun b => BitVec.ofNat 8 b.toNat)⟩
/-- What the candidate process executes: the candidate ELF's `.text`. -/
def IR : Image := ⟨0x11104#64, (candBytes.extract 0x104 0x13c).data.map (fun b => BitVec.ofNat 8 b.toNat)⟩

theorem IL_elf : mixedCodeCheck orig IL = true := by decide +kernel
theorem IR_elf : mixedCodeCheck cand IR = true := by decide +kernel

theorem mL0 : matchSeg IL seg0 = true := by decide +kernel
theorem mL1 : matchSeg IL seg1 = true := by decide +kernel
theorem mR1 : matchSeg IR RelTests.WalkZoneToy.Cand.seg' = true := by decide +kernel
theorem mR0 : matchSeg IR seg0 = true := by decide +kernel

theorem hmL : Matches IL W :=
  matches_image (by decide) lay sz ⟨mL0, mL1, trivial⟩

theorem hmR : Matches IR Conn0.W' := by
  unfold Conn0.W'
  rw [Conn0.set_eq]
  exact matches_image (b := 0x11104#64) (room := 2 ^ 64 - 1) (by decide) (by decide +kernel)
    ⟨rfl, rfl, trivial⟩ ⟨mR0, mR1, trivial⟩

/-- **The ELF toy on the process machine**: from an admitted start of `main` (any floating-point
    registers), if the original executable's process run finishes, the candidate executable's
    process run finishes alike (same exit, same trace), in every environment. -/
theorem process_e2e (Env : Walk.Env) (TE : TokEnv) {s0 : State} {a : Val × TokFp}
    (he : Entry RelTests.WalkZoneToy.Typed.Dmain RelTests.WalkZoneToy.Typed.fn_main.entry s0)
    (hpre : (RelTests.WalkZoneToy.Typed.sig_main.spec TE).pre a s0) (fp : Reg → Word)
    {ml : RV64Mixed.State} (runL : Core.Run (MStepE Env IL Perm.top) MLive ⟨s0, fp⟩ ml) :
    ∃ mr, Core.Run (MStepE Env IR Perm.top) MLive ⟨s0, fp⟩ mr ∧
      ml.integer.exit = mr.integer.exit ∧ ml.integer.trace = mr.integer.trace := by
  have hM := RelTests.WalkZoneToy.Typed.meetsO TE _ RelTests.WalkZoneToy.Typed.main_in
  refine process_total hmL hmR ?_ (hM.1 a s0 he hpre)
    (fun l runL => (Conn0.elf_e2e_total Env TE he hpre (fun _ => 0) runL).2) fp runL
  rintro m ⟨-, hd | hd⟩
  · obtain ⟨-, -, -, hpost⟩ := hd
    obtain ⟨ι', F', -, -, hph, -⟩ := hpost
    rw [show RelTests.WalkZoneToy.Typed.fn_main.sig.post = .ff from rfl] at hph
    simp [Constr.holds, Constr.eval] at hph
  · exact hd.1

/-- Negative: the original `f` is not what the candidate process executes. -/
example : matchSeg IR seg1 = false := by decide +kernel

end RelTests.WalkElfToy.Process
#print axioms RelTests.WalkElfToy.Process.process_e2e
#print axioms RelTests.WalkElfToy.Process.IL_elf
