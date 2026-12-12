import Person.Conv.FastPath.BodyMeets
import Person.Conv.FastPath.CandidatePre
import Person.Conv.Run
import Person.Program.Replacement.Hot
import Person.Conv.Compose
import NoCompiler.ISA.RV64.Rel.Composition.CallProof
import NoCompiler.ISA.RV64.Rel.Progress
import NoCompiler.Deployment.Link.RegionSlice
import NoCompiler.Rel.Symbolic.Agree
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The candidate from the body's call to its return

At the patch's call of the body (`0x10e2e0`, return address `0x10e078`), with the body's
precondition (`Person.Conv.FastPath.CandidatePre.pre_body`), the body returns (its typing, `Person.Conv.FastPath.BodyMeets.meets`,
with its frame) and the patch's epilogue (`ld ra, 24(sp); addi sp, sp, 96; ret`) returns to
conv's caller, outside the hot region `Drc`. -/

namespace Person.Conv.FastPath.CandidateBody
open NoCompiler NoCompiler.Machine NoCompiler.Typed NoCompiler.ISA.RV64.Typed NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.Logic
open NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)
open Person.ConvHot (Drc)
open Person.Conv.FinalImage (cRcF)
open Person.Conv.FastPath.CandidatePre (σL σB shift)

abbrev fB := Person.Conv.FastPath.BodyMeets.fB
/-- The body's callees, as the checker's environment had them. -/
def E2 : ISA.RV64.Typed.Env := Prog.env [] [Export.conv_body_rq_typed.fn_nc_pair_dot,
  Export.conv_body_rq_typed.fn__ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii]
/-- The body's domain: its words and its callees'. -/
def DmB : Dom := fB.domIn E2

theorem meetsB (T : TokEnv) : Meets cRcF DmB 0x10e2e0#64 T σB :=
  Person.Conv.FastPath.BodyMeets.meets T (fB.entry, fB.sig, fB.domIn E2) (List.mem_cons_self ..)

theorem subB : DmB.sub Drc := Dom.sub_of_subB (by native_decide)
theorem ret_out : ¬ DmB.mem 0x10e078#64 := by native_decide

/-- Instructions at `T`, from a check of the code. -/
theorem hasI_of_check {c : Code} {T : Word} {is : List Instr}
    (h : (List.range is.length).all (fun k => c.instr (T + BitVec.ofNat 64 (4 * k)) == is[k]?) = true) :
    Person.Conv.Run.HasI c T is := by
  intro k hk
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simpa [List.getElem?_eq_getElem hk] using this

/-- The patch's epilogue after the body's return. -/
def epi : List Instr := [.load .ld 1 2 24#12, .iop .addi 2 2 96#12, .jalr 0 1 0#12]
theorem epi_has : Person.Conv.Run.HasI cRcF 0x10e078#64 epi := hasI_of_check (by native_decide)
theorem epi_sub : Dom.sub ([(0x10e078#64, 4 * epi.length)] : Dom) Drc := Dom.sub_of_subB (by native_decide)

/-- The patch restores the saved link and its 96-byte frame. Its final
three instructions preserve every memory byte. -/
theorem epi_return {v : State} (hpc : v.pc = 0x10e078#64) (hlive : v.exit = none)
    (hal : aligned (v.reg 2 + 24#64) 8)
    (hra : loadVal .ld v.mem (v.reg 2 + 24#64) = 0x8be18#64) :
    Reach cRcF Perm.top Drc (fun t => t.pc = 0x8be18 ∧ t.exit = none ∧
      t.reg 2 = v.reg 2 + 96 ∧ t.mem = v.mem) v := by
  have h := epi_has
  have hea : ea v 2 24#12 = v.reg 2 + 24#64 := by simp [ea]
  refine Person.Conv.Run.stepAt (k := 0) h epi_sub (by decide) (by decide) (by simp [hpc])
    hlive (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top _ _ (by decide)) ?_
  simp only [epi, List.getElem_cons_zero, exec, hea, LdOp.width, hal, ite_true, NoCompiler.ISA.RV64.Reach.opt_some]
  refine Person.Conv.Run.stepAt (k := 1) h epi_sub (by decide) (by decide)
    (by simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, hpc]) (by simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, hlive])
    (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top _ _ (by decide)) ?_
  simp only [epi, List.getElem_cons_succ, List.getElem_cons_zero, exec, NoCompiler.ISA.RV64.Reach.opt_some]
  refine Person.Conv.Run.stepAt (k := 2) h epi_sub (by decide) (by decide)
    (by simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, hpc]) (by simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, hlive])
    (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top _ _ (by decide)) ?_
  simp only [epi, List.getElem_cons_succ, List.getElem_cons_zero, exec, jumpTo]
  have hra' : loadVal .ld v.mem (v.regs 2 + 24#64) = 0x8be18#64 := by simpa [NoCompiler.ISA.RV64.State.reg] using hra
  simp (config := { decide := true }) only [NoCompiler.ISA.RV64.State.reg, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.upd, hra',
    ite_false, ite_true]
  simp only [show (0x8be18#64 + (0#12).signExtend 64) &&& ~~~1 = 0x8be18#64 by decide,
    NoCompiler.ISA.RV64.Reach.opt_some]
  exact Core.Reach.done ⟨rfl, hlive, rfl, rfl⟩

/-- The original termination rule follows from the precise return effect. -/
theorem epi_reach {v : State} (hpc : v.pc = 0x10e078#64) (hlive : v.exit = none)
    (hal : aligned (v.reg 2 + 24#64) 8)
    (hra : loadVal .ld v.mem (v.reg 2 + 24#64) = 0x8be18#64) :
    Reach cRcF Perm.top Drc (fun t => ¬ inDom Drc t) v :=
  (epi_return hpc hlive hal hra).mono fun t h => by
    intro inside
    have outside : ¬ Drc.mem 0x8be18 := by decide +kernel
    exact outside (h.1 ▸ inside.1)

/-- A top-permission step from a state with a `P`-step is a `P`-step (same instruction; an
    `ecall`'s permission is already checked by the `P`-step). -/
theorem step_back {c : Code} {P : Perm} {s s1 s' : State} (h1 : Step c P s s1)
    (h : Step c Perm.top s s') : Step c P s s' := by
  cases h1 with
  | exec hx hi hok hex =>
    cases h with
    | exec _ hi' _ hex' => rw [hi] at hi'; cases hi'; exact .exec hx hi hok hex'
    | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; simp [NoCompiler.ISA.RV64.exec_ecall] at hex
  | sys hx hi hok hs =>
    cases h with
    | exec _ hi' _ hex' => rw [hi] at hi'; cases hi'; simp [NoCompiler.ISA.RV64.exec_ecall] at hex'
    | sys _ _ _ hs' => exact .sys hx hi hok hs'

/-- A run of a function in its domain `D ⊆ D'`, under `P`, is one under the top permission in `D'`. -/
theorem reach_widen {c : Code} {P : Perm} {D D' : Dom} {Q : State → Prop} {s : State}
    (hsub : D.sub D') (h : Reach c P D Q s) : Reach c Perm.top D' Q s :=
  Core.Reach.lift h (fun _ hd => hsub _ hd) (fun _ _ st => st.mono (Machine.Perm.le_top P))
    (fun _ _ _ ⟨_, h1⟩ st => step_back h1 st)

/-- A finished run of code `c` in `D` (no `ecall` there, and `c'` has the same instructions in
    `D ⊆ D'`) followed by a `Reach` of `c'` from its end is a `Reach` of `c'` from its start: the
    step is deterministic off `ecall`. -/
theorem reach_of_run {c c' : Code} {D D' : Dom} {Q : State → Prop} {s u : State}
    (hag : ∀ t, inDom D t → D'.mem t.pc ∧ c'.instr t.pc = c.instr t.pc ∧ c.instr t.pc ≠ some .ecall)
    (run : Core.Run (Step c Perm.top) (inDom D) s u) (hu : Reach c' Perm.top D' Q u) :
    Reach c' Perm.top D' Q s := by
  induction run with
  | done _ => exact hu
  | @step t t1 _ hin st _ ih =>
    obtain ⟨hd, hc, hne⟩ := hag t hin
    have st' : Step c' Perm.top t t1 := Person.Conv.Compose.step_code hc.symm st
    refine .step hd ⟨t1, st'⟩ (fun t2 h2 => ?_)
    have : t2 = t1 := by
      cases st' with
      | exec _ hi hok hex =>
        cases h2 with
        | exec _ hi' _ hex' => rw [hi] at hi'; cases hi'; rw [hex] at hex'; cases hex'; rfl
        | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; simp [NoCompiler.ISA.RV64.exec_ecall] at hex
      | sys _ hi _ _ => exact absurd (hc ▸ hi) hne
    exact this ▸ (ih hu)

/-- **The body's call to the patch's return.** At the body's entry with its precondition, the
    return address `0x10e078`, and conv's caller saved at `sp + 24` outside what the body may
    write, the candidate leaves the hot region. -/
theorem body_reach (T : TokEnv) {ι : Val} {F : TokFp} {u : State}
    (he : Entry DmB 0x10e2e0#64 u) (hpre : σB.Pre T ι F u) (hra : u.reg Reg.ra = 0x10e078#64)
    (hsaved : loadVal .ld u.mem (u.reg 2 + 24#64) = 0x8be18#64)
    (hkeep : ∀ i, i < 8 → ¬ ((σB.spec T).perm (ι, F) u).writable (u.reg 2 + 24#64 + BitVec.ofNat 64 i)) :
    Reach cRcF Perm.top Drc (fun t => ¬ inDom Drc t) u := by
  have hx := (meetsB T).frame (ι, F) u he hpre
  refine Core.Reach.trans (reach_widen subB hx) ?_
  rintro v ⟨_, hdone, hmem⟩
  rcases hdone with ⟨hlive, hpc, hpres, _⟩ | ⟨hexit, _⟩
  · have hsp : v.reg 2 = u.reg 2 := hpres 2 (by decide)
    refine epi_reach (by rw [hpc, hra]) hlive ?_ ?_
    · rw [hsp]
      have h16 : aligned (u.reg 2) 16 := he.sp
      have h8 : aligned (u.reg 2) 8 := by unfold aligned at *; omega
      exact Person.Conv.Run.aligned_add (o := 24) h8 (by decide) (by decide)
    · rw [hsp, ← hsaved]
      exact NoCompiler.Rel.Reorder.loadVal_congr .ld _ fun i hi => hmem _ (hkeep i hi)
  · exact .done fun ⟨_, hl⟩ => hexit hl

end Person.Conv.FastPath.CandidateBody
