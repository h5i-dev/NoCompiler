import NoCompiler.Rel.Replacement.MultiRegion
import NoCompiler.ISA.AArch64.Rel.Replacement.Context

/-!
# AArch64 instance of ISA-generic multi-region whole-program replacement

Instantiates `NoCompiler.Rel.Replacement.MultiRegion.MixedMach 64` for AArch64 using `NoCompiler.ISA.AArch64.Lowering.isa` (the same
`IsaLowering 64` used by `Rel/Replacement/Context/AArch64.lean` and the unzip proof).

- `a64Mach`: works over any decoded instruction map `Word → Option Arm64.Instr` (covering both
  `NoCompiler.ISA.AArch64.instrAt c` for a `Code` image and segmented ELF maps), with deterministic `svc #0`
  handoff `Env := Arm64.State → Arm64.State`.
- `a64CodeMach`: specializes `a64Mach` to `Code` (bare-metal / no-`svc` programs where
  `NoCompiler.ISA.AArch64.Step c (Machine.Perm.top 64)` coincides with `LoweredStep NoCompiler.ISA.AArch64.Lowering.isa (NoCompiler.ISA.AArch64.instrAt c)`).
- `refineMM_step`: lifts `NoCompiler.Rel.Replacement.MultiRegion.refineMM a64CodeMach` directly to
  `Core.TotalRefine (NoCompiler.ISA.AArch64.Step codeL (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.Step codeR (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.InD P) (NoCompiler.ISA.AArch64.InD P)`.
-/
namespace NoCompiler.ISA.AArch64.Rel.Replacement.MultiRegion
open NoCompiler.ISA.AArch64.Typed
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Core NoCompiler.Rel.Replacement
open NoCompiler.Rel.Replacement.MultiRegion
open NoCompiler.Rel.Replacement.Safe (FaultFreeS TermS)

/-- AArch64 running predicate: `s.status = .Running`. -/
def live (s : Arm64.State) : Prop := s.status = .Running

theorem live_ag {Z : Word → Prop} {s t : Arm64.State} (ag : AgM NoCompiler.ISA.AArch64.Lowering.isa Z s t) :
    live s ↔ live t := by
  have h : (NoCompiler.ISA.AArch64.Lowering.view s).aux.status = (NoCompiler.ISA.AArch64.Lowering.view t).aux.status :=
    congrArg Arm64.State.status (agm_aux ag)
  simp [NoCompiler.ISA.AArch64.Lowering.view] at h
  simp [live, h]

/-- `svc #0` is not lowered by `NoCompiler.ISA.AArch64.Lowering.lower` (so `LoweredStep` and `isHandoff` are disjoint). -/
theorem lower_svc_none : NoCompiler.ISA.AArch64.Lowering.lower (.system false 0#16) = none := by
  decide

/-- **AArch64 `MixedMach 64`** over decoded instruction maps `Word → Option Arm64.Instr`, with an
    environment `Arm64.State → Arm64.State` answering `svc #0`. -/
def a64Mach : MixedMach 64 :=
  MixedMach.ofLowering NoCompiler.ISA.AArch64.Lowering.isa (Word → Option Arm64.Instr) (Arm64.State → Arm64.State)
    (fun code pc => code pc) live live_ag
    (fun code pc => code pc = some (.system false 0#16))
    (fun E s => E s)
    (fun code s t hstep hh => by
      obtain ⟨i, ops, hci, hl, _, _, _⟩ := hstep
      change code s.pc = some (.system false 0#16) at hh
      change code s.pc = some i at hci
      rw [hh] at hci; cases hci
      change NoCompiler.ISA.AArch64.Lowering.lower (.system false 0#16) = some ops at hl
      rw [lower_svc_none] at hl; cases hl)

/-- **Bare AArch64 `MixedMach 64`** over `Code` (no `svc` handoffs). -/
def a64CodeMach : MixedMach 64 :=
  MixedMach.ofBareLowering NoCompiler.ISA.AArch64.Lowering.isa Code NoCompiler.ISA.AArch64.instrAt live live_ag

theorem inP_iff (P : Machine.Dom 64) (s : Arm64.State) :
    inP a64CodeMach P s ↔ NoCompiler.ISA.AArch64.InD P s := Iff.rfl

/-- Every instruction in `c` at pcs of `P` lowers to a `sys`-free micro-op list and is neither
    an extension instruction nor `svc #0`. -/
def CodeLowered (c : Code) (P : Machine.Dom 64) : Prop :=
  ∀ pc, P.mem pc →
    NoCompiler.ISA.AArch64.extAt c pc = none ∧
    NoCompiler.ISA.AArch64.instrAt c pc ≠ some (.system false 0#16) ∧
    ∀ i, NoCompiler.ISA.AArch64.instrAt c pc = some i → lowerOk NoCompiler.ISA.AArch64.Lowering.isa i = true

/-- Pointwise equivalence between `a64CodeMach.step () c` and `NoCompiler.ISA.AArch64.Step c (Machine.Perm.top 64)` on `P`. -/
theorem step_iff_a64Step {c : Code} {P : Machine.Dom 64} (hlow : CodeLowered c P)
    {s t : Arm64.State} (hs : NoCompiler.ISA.AArch64.InD P s) :
    a64CodeMach.step () c s t ↔ NoCompiler.ISA.AArch64.Step c (Machine.Perm.top 64) s t := by
  obtain ⟨hext, hnsvc, hok⟩ := hlow s.pc hs.1
  constructor
  · intro h
    obtain ⟨i, _, hci, _, _, hiok, hex⟩ := h
    have hne : i ≠ .system false 0#16 := fun e => hnsvc (e ▸ hci)
    exact (NoCompiler.ISA.AArch64.Rel.Replacement.Context.checkedStep_iff hci hne).mpr ⟨i, hci, hiok, hex⟩
  · intro h
    cases h with
    | exec hrun hi hiok hrun' =>
      obtain ⟨ops, hl, hsf⟩ := lowerOk_spec (hok _ hi)
      refine ⟨_, ops, hi, hl, hsf, hiok, ?_⟩
      change NoCompiler.ISA.AArch64.Lowering.execute _ s = some _
      simp [NoCompiler.ISA.AArch64.Lowering.execute, hrun, hrun']
    | ext _ he _ _ => rw [hext] at he; cases he
    | svc _ hi _ _ => exact absurd hi hnsvc

/-- A segment certificate on `NoCompiler.ISA.AArch64.Step` gives a `Seg a64CodeMach`. -/
def segOfA64Step {codeL codeR : Code} {P : Machine.Dom 64} {Z : Word → Prop}
    (hL : CodeLowered codeL P) (hR : CodeLowered codeR P)
    (D : Machine.Dom 64) (e : Word) (Pre : Arm64.State → Prop)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hmatch : ∀ l r, live l → l.pc = e → Pre l → AgM NoCompiler.ISA.AArch64.Lowering.isa Z l r →
      ∀ l', Core.Run (NoCompiler.ISA.AArch64.Step codeL (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.InD D) l l' →
        ∃ r', Core.Run (NoCompiler.ISA.AArch64.Step codeR (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.InD D) r r' ∧ AgM NoCompiler.ISA.AArch64.Lowering.isa Z l' r') :
    Seg a64CodeMach () codeL codeR Z where
  D := D
  e := e
  Pre := Pre
  matchR l r hl hpc hpre ag l' run := by
    have runA := run_of_step_iff (inP_iff D)
      (fun u _ hu => step_iff_a64Step hL ⟨hsub _ hu.1, hu.2⟩) run
    obtain ⟨r', hr', ag'⟩ := hmatch l r hl hpc hpre ag l' runA
    refine ⟨r', run_of_step_iff (fun u => (inP_iff D u).symm)
      (fun u _ hu => (step_iff_a64Step hR ⟨hsub _ hu.1, hu.2⟩).symm) hr', ag'⟩

/-- **Multi-region whole-program refinement directly on `NoCompiler.ISA.AArch64.Step`**: instantiates
    `NoCompiler.Rel.Replacement.MultiRegion.refineMM a64CodeMach` and transports across `step_iff_a64Step`. -/
theorem refineMM_step {codeL codeR : Code} {P : Machine.Dom 64} {s0 r0 : Arm64.State}
    {Z : Word → Prop} {gs : List (Seg a64CodeMach () codeL codeR Z)}
    (hL : CodeLowered codeL P) (hR : CodeLowered codeR P)
    (hdisj : Disjoint a64CodeMach gs)
    (hfetch : ∀ pc, ¬ (unionD a64CodeMach gs).mem pc → NoCompiler.ISA.AArch64.instrAt codeL pc = NoCompiler.ISA.AArch64.instrAt codeR pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    (ag0 : AgM NoCompiler.ISA.AArch64.Lowering.isa Z s0 r0)
    (hsafe : FaultFreeS (a64CodeMach.step () codeL) (inP a64CodeMach P) s0)
    (hterm : TermS (a64CodeMach.step () codeL) (inP a64CodeMach P) s0)
    (hcfi : CfiHyps a64CodeMach () codeL codeR P s0 Z gs)
    (hentry : EntryHyps a64CodeMach () codeL codeR P s0 Z gs)
    (hmiss : MissHyp a64CodeMach () codeL P s0 (unionD a64CodeMach gs) Z) :
    Core.TotalRefine (NoCompiler.ISA.AArch64.Step codeL (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.Step codeR (Machine.Perm.top 64))
      (NoCompiler.ISA.AArch64.InD P) (NoCompiler.ISA.AArch64.InD P) (InvMM a64CodeMach () codeL codeR P s0 Z gs) s0 r0 :=
  totalRefine_of_step_iff (inP_iff P) (inP_iff P)
    (fun _ _ hu => step_iff_a64Step hL hu)
    (fun _ _ hu => step_iff_a64Step hR hu)
    (refineMM a64CodeMach hdisj hfetch hsub ag0 hsafe hterm hcfi hentry hmiss
      (sysHyp_of_noHandoff a64CodeMach (fun _ h => h)))

/-- H-safe and H-term on `a64CodeMach` from an `NoCompiler.ISA.AArch64.Exec` proof on `P`. -/
theorem safe_term_of_exec {c : Code} {P : Machine.Dom 64} {Q : Arm64.State → Prop}
    {s0 : Arm64.State} (hlow : CodeLowered c P) (h : NoCompiler.ISA.AArch64.Exec c (Machine.Perm.top 64) P Q s0) :
    FaultFreeS (a64CodeMach.step () c) (inP a64CodeMach P) s0 ∧
      TermS (a64CodeMach.step () c) (inP a64CodeMach P) s0 :=
  NoCompiler.Rel.Replacement.MultiRegion.safe_term_of_exec a64CodeMach
    (exec_of_step_iff (fun u => (inP_iff P u).symm)
      (fun _ _ hu => (step_iff_a64Step hlow hu).symm) h)

end NoCompiler.ISA.AArch64.Rel.Replacement.MultiRegion
