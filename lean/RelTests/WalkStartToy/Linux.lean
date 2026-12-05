import RelTests.WalkStartToy.Start
import NoCompiler.Rel.WalkProcess
/-!
**The ELF walk toy from the kernel's initial state, on the process machine** (review of #82,
P0-1 (c) + (d)).

Two Linux processes, one per executable (`walk-start-orig.elf`, `walk-start-cand.elf`), started by
the kernel with the same input and layout (`LinuxRV64.initial`, `Linux.Legal`), the same
floating-point registers: if the original process finishes, the candidate process finishes alike
(same exit code, same trace), in every environment.

* process machine: both run the bytes of their ELF's `.text` (`mixedCodeCheck`) on
  `RV64Mixed.ProcessStep`; every 32-bit word of the walker's images is the same ordinary integer
  instruction there (`matchSeg`), so the original's process run is a 32-bit run (`run_down`, the
  type checker's `Reach`), and the candidate's 32-bit run a process run (`run_up`);
* initial memories differ in `f`'s bytes only (`mem_same`); the original never reads them (its
  permission is the `argc` word and its stack frame, `Start.avoid`), so its run from the
  candidate's memory ends alike (`frame_total`);
* `_start` takes the initial state to an admitted start of `main` (`Start.start_entry`,
  `start_pre`), where the walker applies (`Conn0.elf_e2e_total`).

Assumption beyond the ELFs: `16 ≤ policy.stackHeadroom` (main's frame lies in the stack mapping).
-/
set_option maxRecDepth 100000
namespace RelTests.WalkStartToy.Linux
open NoCompiler NoCompiler.Typed NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.Walk NoCompiler.Rel.Agree
open RelTests.WalkStartToy.Start
open NoCompiler.Rel.RV64Mixed (Image)

theorem orig_entry : orig.entry = 0x1113c#64 := by rfl
theorem cand_entry : cand.entry = 0x1113c#64 := by rfl

/-- The stack facts the start needs, from `Legal`. -/
theorem legal_sp {policy : Linux.Policy} {input : Linux.Input} {layout : Linux.Layout}
    (hpol : 16 ≤ policy.stackHeadroom) (legal : Linux.Legal policy orig input layout) :
    16 ≤ layout.sp.toNat ∧ layout.sp.toNat + 8 ≤ 2 ^ 64 ∧
      (0x1113c + 16 ≤ layout.sp.toNat ∨ layout.sp.toNat + 8 ≤ 0x11120) := by
  have r := legal.stackReserve
  have v := legal.stringsAfterVectors
  have f := legal.stringsFit
  have fits := legal.stackFits
  have d := legal.disjoint segT (by rw [orig_segs]; exact List.mem_singleton_self _)
  rw [orig_page] at d
  simp only [segT, Segment.pageEnd, Segment.pageStart, Segment.endAddress, linux4K] at d
  refine ⟨by omega, by omega, by omega⟩

def P (TE : TokEnv) (s : State) : Perm := (Typed.sig_main.spec TE).perm (arg s) (st3 s)
def Q (TE : TokEnv) (s : State) (m : State) : Prop :=
  Final Typed.Dmain m ∧ (Typed.sig_main.spec TE).Done (arg s) (st3 s) m

theorem hQ (TE : TokEnv) (s : State) : ∀ m, Q TE s m → m.exit ≠ none := by
  rintro m ⟨-, hd | hd⟩
  · obtain ⟨-, -, -, hpost⟩ := hd
    obtain ⟨ι', F', -, -, hph, -⟩ := hpost
    rw [show Typed.sig_main.post = .ff from rfl] at hph
    simp [Constr.holds, Constr.eval] at hph
  · exact hd.1

/-- `main`'s region and `_start`. -/
def D' : Dom := (0x1113c#64, 12) :: Typed.Dmain

/-- Every path of the original from the initial state has a successor (type checker, through
    `_start`). -/
theorem reach0 (TE : TokEnv) {s : State} (hpc : s.pc = 0x1113c#64) (live : s.exit = none)
    (sp16 : aligned (s.reg 2) 16) (lo : 16 ≤ (s.reg 2).toNat) (hi : (s.reg 2).toNat + 8 ≤ 2 ^ 64) :
    NoCompiler.Reach W (P TE s) D' (Q TE s) s := by
  have hM := Typed.meetsO TE _ RelTests.WalkZoneToy.Typed.main_in
  have h3 : NoCompiler.Reach W (P TE s) Typed.Dmain (Q TE s) (st3 s) :=
    hM.1 (arg s) (st3 s) (start_entry s live sp16) (start_pre TE s sp16 lo hi)
  have h3' := reach_widen (D' := D') (fun x h => by
    simp only [D', Dom.mem, List.any_cons, Bool.or_eq_true] at h ⊢; exact Or.inr h) h3
  have p1 : (st1 s).pc = 0x11140#64 := by rw [pc1, hpc]; rfl
  have p2 : (st2 s).pc = 0x11144#64 := by rw [pc2, hpc]; rfl
  refine reach_prepend (i := i1) (by rw [hpc]; decide) (by rw [hpc]; exact w1) (by decide) trivial (x1 s) live ?_
  refine reach_prepend (i := i2) (by rw [p1]; decide) (by rw [p1]; exact w2) (by decide) trivial (x2 s)
    (by rw [exit1]; exact live) ?_
  exact reach_prepend (i := i3) (by rw [p2]; decide) (by rw [p2]; exact w3) (by decide) trivial (x3 s hpc)
    (by rw [exit2]; exact live) h3'

/-- **32-bit machine, from the kernel's initial states.** -/
theorem base_e2e (Env : Walk.Env) (TE : TokEnv) {policy : Linux.Policy} (hpol : 16 ≤ policy.stackHeadroom)
    (input : Linux.Input) (choice : LinuxRV64.Choice)
    (legal : Linux.Legal policy orig input choice.toLayout) {l : State}
    (runL : Core.Run (StepE Env W Perm.top) Live (LinuxRV64.initial orig input choice) l) :
    ∃ r, Core.Run (StepE Env Conn0.W' Perm.top) Live (LinuxRV64.initial cand input choice) r ∧
      l.exit = r.exit ∧ l.trace = r.trace := by
  generalize hsL : LinuxRV64.initial orig input choice = sL at runL
  generalize hsR : LinuxRV64.initial cand input choice = sR
  obtain ⟨lo, hi, hdis⟩ := legal_sp hpol legal
  have sp16 : aligned (sL.reg 2) 16 := by rw [← hsL]; exact legal.spAligned
  have pcL : sL.pc = 0x1113c#64 := by rw [← hsL]; exact orig_entry
  have pcR : sR.pc = 0x1113c#64 := by rw [← hsR]; exact cand_entry
  have liveL : sL.exit = none := by rw [← hsL]; simp only [LinuxRV64.initial]
  have liveR : sR.exit = none := by rw [← hsR]; simp only [LinuxRV64.initial]
  have lo : 16 ≤ (sL.reg 2).toNat := by rw [← hsL]; exact lo
  have hi : (sL.reg 2).toNat + 8 ≤ 2 ^ 64 := by rw [← hsL]; exact hi
  have hdis : 0x1113c + 16 ≤ (sL.reg 2).toNat ∨ (sL.reg 2).toNat + 8 ≤ 0x11120 := by rw [← hsL]; exact hdis
  have eR : sR.reg 2 = sL.reg 2 := by
    rw [← hsL, ← hsR]; exact (LinuxRV64.initial_sp _ _ _).trans (LinuxRV64.initial_sp _ _ _).symm
  have hR0 := reach0 TE pcL liveL sp16 lo hi
  have ag : AgreeZ (fun _ => true) R sL sR :=
    ⟨by rw [pcL, pcR], fun x hx => by rw [← hsL, ← hsR]; exact mem_same _ x hx,
      by rw [← hsL, ← hsR]; simp only [LinuxRV64.initial], by rw [liveL, liveR],
      fun r _ => by rw [← hsL, ← hsR]; simp only [LinuxRV64.initial, State.reg]⟩
  obtain ⟨r1, run1, ex1, tr1⟩ :=
    frame_total (avoid TE sL lo hi hdis) (hQ TE sL) runL hR0 sR ag
  have p1 : (st1 sR).pc = 0x11140#64 := by rw [pc1, pcR]; rfl
  have p2 : (st2 sR).pc = 0x11144#64 := by rw [pc2, pcR]; rfl
  have run1' := run_peel (by rw [p2]; exact w3) (by decide) (x3 sR pcR) (by rw [exit2]; exact liveR)
    (run_peel (by rw [p1]; exact w2) (by decide) (x2 sR) (by rw [exit1]; exact liveR)
      (run_peel (by rw [pcR]; exact w1) (by decide) (x1 sR) liveR run1))
  have sp16R : aligned (sR.reg 2) 16 := by rw [eR]; exact sp16
  obtain ⟨r, runR, ex, tr⟩ := (Conn0.elf_e2e_total Env TE (start_entry sR liveR sp16R)
    (start_pre TE sR sp16R (by rw [eR]; exact lo) (by rw [eR]; exact hi)) (fun _ => 0) run1').2
  refine ⟨r, ?_, ex1.trans ex, tr1.trans tr⟩
  exact run_prepend (i := i1) (by rw [pcR]; exact w1') (by decide) trivial (x1 sR) liveR
    (run_prepend (i := i2) (by rw [p1]; exact w2') (by decide) trivial (x2 sR) (by rw [exit1]; exact liveR)
      (run_prepend (i := i3) (by rw [p2]; exact w3') (by decide) trivial (x3 sR pcR) (by rw [exit2]; exact liveR) runR))

/-! ## The process machine -/

/-- What the original process executes: the original ELF's `.text` (file 0x104..0x148). -/
def IL : Image := ⟨0x11104#64, (origBytes.extract 0x104 0x148).data.map (fun b => BitVec.ofNat 8 b.toNat)⟩
def IR : Image := ⟨0x11104#64, (candBytes.extract 0x104 0x148).data.map (fun b => BitVec.ofNat 8 b.toNat)⟩

theorem IL_elf : mixedCodeCheck orig IL = true := by decide +kernel
theorem IR_elf : mixedCodeCheck cand IR = true := by decide +kernel

theorem hmL : Matches IL W :=
  matches_image (by decide) lay sz
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem hmR : Matches IR Conn0.W' := by
  unfold Conn0.W'
  rw [Conn0.set_eq]
  exact matches_image (b := 0x11104#64) (room := 2 ^ 64 - 1) (by decide) (by decide +kernel)
    ⟨rfl, rfl, rfl, trivial⟩ ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

/-- **The two executables as Linux processes.** For every legal start (same input, same stack
    layout, any registers the kernel leaves, any floating-point registers): if the original
    process (the bytes `walk-start-orig.elf` loads, executed by `RV64Mixed.ProcessStep`) finishes,
    the candidate process (`walk-start-cand.elf`) finishes alike — same exit, same trace — in
    every environment. -/
theorem linux_e2e (Env : Walk.Env) (TE : TokEnv) {policy : Linux.Policy} (hpol : 16 ≤ policy.stackHeadroom)
    (input : Linux.Input) (choice : LinuxRV64.Choice)
    (legal : Linux.Legal policy orig input choice.toLayout) (fp : Reg → Word) {ml : RV64Mixed.State}
    (runL : Core.Run (MStepE Env IL Perm.top) MLive ⟨LinuxRV64.initial orig input choice, fp⟩ ml) :
    ∃ mr, Core.Run (MStepE Env IR Perm.top) MLive ⟨LinuxRV64.initial cand input choice, fp⟩ mr ∧
      ml.integer.exit = mr.integer.exit ∧ ml.integer.trace = mr.integer.trace := by
  obtain ⟨lo, hi, -⟩ := legal_sp hpol legal
  have hR0 := reach0 TE (s := LinuxRV64.initial orig input choice) orig_entry rfl legal.spAligned lo hi
  obtain ⟨runB, -⟩ := run_down (W := W) hmL (hQ TE _) runL hR0
  obtain ⟨r, runR, ex, tr⟩ := base_e2e Env TE hpol input choice legal runB
  exact ⟨⟨r, fp⟩, run_up hmR runR, ex, tr⟩

end RelTests.WalkStartToy.Linux
#print axioms RelTests.WalkStartToy.Linux.linux_e2e
#print axioms RelTests.WalkStartToy.Linux.IL_elf
