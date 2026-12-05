import NoCompiler.Rel.Main
import NoCompiler.Rel.LinkedRegion
import NoCompiler.Rel.RegionSlice
import RelTests.Sum
/-!
# Whole-program equivalence of `C1; B; C2` and `C1; B′; C2` from existing theorems only

Same layout (ρ = id). `C1` = `jal ra, B`, `C2` = `li a7, 93; ecall` (exit with `a0`),
`B` = `sumL`, `B′` = `sumR` (RelTests/Sum.lean), both placed at 0x2000 (position independent).

Existing theorems used: `Rel.check_sound` (B ≃ B′), `Rel.step_iff_of_same_decode` (shared
steps), `Code.entryDomain_fetch` (LinkedRegion: the whole images agree with the slices on B's
instruction addresses). Two helper lemmas below only package these.

What the existing theorems do not give is passed as explicit hypotheses, named after the
obligation list in PROGRESS.md (`O2-return`).
-/
namespace RelTests.E2EToy
open NoCompiler NoCompiler.Rel

/-! ## Helpers (packaging of existing lemmas) -/

/-- A shared non-ECALL instruction has the same successor in both images. -/
theorem step_same {L R : Code} {P : Perm} {s t t' : State}
    (same : L.instr s.pc = R.instr s.pc) (notSys : L.instr s.pc ≠ some .ecall)
    (hL : Step L P s t) (hR : Step R P s t') : t = t' := by
  have hR' := (step_iff_of_same_decode same).mpr hR
  cases hL with
  | exec _ hi _ hx =>
    cases hR' with
    | exec _ hi' _ hx' =>
      rw [hi] at hi'; cases hi'; rw [hx] at hx'; exact Option.some.inj hx'
    | sys _ hi' _ _ => exact absurd hi' notSys
  | sys _ hi _ _ => exact absurd hi notSys

/-- Split a whole-process run at the first state outside region `D`; inside `D` the whole image
    steps like the slice `B`, so the prefix is a `Rel.Run` of the slice. -/
theorem run_split {W B : Code} {D : Dom} {s l : State}
    (agree : ∀ pc, D.mem pc → W.instr pc = B.instr pc)
    (run : Core.Run (Step W Perm.top) (fun u => u.exit = none) s l) :
    ∃ m, NoCompiler.Rel.Run B D s m ∧
      Core.Run (Step W Perm.top) (fun u => u.exit = none) m l := by
  induction run with
  | done h => exact ⟨_, .done (Or.inr h), .done h⟩
  | @step u u₁ _ live st rest ih =>
    by_cases hd : D.mem u.pc
    · obtain ⟨m, hB, hW⟩ := ih
      exact ⟨m, .step hd ((step_iff_of_same_decode (agree _ hd)).mp st) hB, hW⟩
    · exact ⟨u, .done (Or.inl hd), .step live st rest⟩

/-! ## The programs -/

def BL : Code := ⟨0x2000#64, Sum.sumL.words⟩
def BR : Code := Sum.sumR
/-- B's instruction addresses (one byte each): the domain of both slices. -/
def DB : Dom := Code.entryDomain BL.entries

/-- `jal ra, +16` (to 0x2000); `addi a7, zero, 93`; `ecall`; `nop` (padding). -/
def ctx : Array (BitVec 32) := #[0x010000ef#32, 0x05d00893#32, 0x00000073#32, 0x00000013#32]
def PA : Code := ⟨0x1ff0#64, ctx ++ Sum.sumL.words⟩
def PB : Code := ⟨0x1ff0#64, ctx ++ Sum.sumR.words⟩

/-- The certificate of Sum.lean with the left loop head moved with the code. -/
def certB : Cert := { Sum.cert with cuts := Sum.cert.cuts.map fun C => { C with pcL := 0x2008#64 } }

theorem B_ok : check BL DB 0x2000 BR DB 0x2000 certB = true := by decide +kernel

theorem B_equiv : PartialEquiv BL DB 0x2000 BR DB 0x2000 certB.Pre certB.obs := check_sound B_ok

theorem PA_binds : PA.Binds BL.entries := by decide +kernel
theorem BL_binds : BL.Binds BL.entries := by decide +kernel
theorem PB_binds : PB.Binds BR.entries := by decide +kernel
theorem BR_binds : BR.Binds BR.entries := by decide +kernel
theorem domR : Code.entryDomain BR.entries = DB := by decide +kernel


/-! ## Whole program -/

def Live (u : State) : Prop := u.exit = none

/-- The state after `C1` (the call). -/
def callState (s : State) : State := (s.setReg 1 0x1ff4#64).setPc 0x2000#64

theorem agreeL : ∀ pc, DB.mem pc → PA.instr pc = BL.instr pc := fun _ h => by
  unfold Code.instr; rw [Code.entryDomain_fetch PA_binds BL_binds h]

theorem agreeR : ∀ pc, DB.mem pc → PB.instr pc = BR.instr pc := fun _ h => by
  unfold Code.instr; rw [Code.entryDomain_fetch PB_binds BR_binds (domR ▸ h)]

/-- `C1`: from 0x1ff0 both images make the same call. -/
theorem c1_step {W : Code} {s t : State} (hpc : s.pc = 0x1ff0#64)
    (hi : W.instr 0x1ff0#64 = some (.jal 1 0x000010#21)) (st : Step W Perm.top s t) :
    t = callState s := by
  cases st with
  | exec _ hi' _ hx =>
    rw [hpc, hi] at hi'; cases hi'
    simp only [exec, jumpTo, hpc] at hx
    split at hx
    · cases hx; rfl
    · cases hx
  | sys _ hi' _ _ => rw [hpc, hi] at hi'; cases hi'

/-- `C2` (`li a7, 93; ecall`) from a live state at 0x1ff4: exit with `a0`. -/
theorem c2_run {W : Code} {m l : State} (hpc : m.pc = 0x1ff4#64) (live : m.exit = none)
    (h4 : W.instr 0x1ff4#64 = some (.iop .addi 17 0 0x05d#12))
    (h8 : W.instr 0x1ff8#64 = some .ecall)
    (run : Core.Run (Step W Perm.top) Live m l) :
    l.exit = some (m.reg 10) ∧ l.trace = m.trace ++ [.exit (m.reg 10)] := by
  have v : evalI .addi (m.reg 0) ((0x05d#12).signExtend 64) = 93#64 := by
    simp [evalI, State.reg]
  cases run with
  | done h => exact absurd live h
  | step _ st1 rest1 =>
    have e1 : ∀ t, Step W Perm.top m t → t = (m.setReg 17 93#64).setPc 0x1ff8#64 := by
      intro t st
      cases st with
      | exec _ hi' _ hx =>
        rw [hpc, h4] at hi'; cases hi'
        simp only [exec, hpc] at hx; cases hx; rw [v]; rfl
      | sys _ hi' _ _ => rw [hpc, h4] at hi'; cases hi'
    cases e1 _ st1
    have a7 : ((m.setReg 17 93#64).setPc 0x1ff8#64).reg Reg.a7 = 93#64 := by
      simp [State.reg, State.setReg, State.setPc, State.upd, Reg.a7]
    have a0 : ((m.setReg 17 93#64).setPc 0x1ff8#64).reg Reg.a0 = m.reg 10 := by
      simp [State.reg, State.setReg, State.setPc, State.upd, Reg.a0]
    cases rest1 with
    | done h => exact absurd (by simp [Live, State.setPc, State.setReg, live]) h
    | step _ st2 rest2 =>
      cases st2 with
      | exec _ hi' _ hx =>
        simp only [State.setPc] at hi'
        rw [h8] at hi'; cases hi'; simp [exec_ecall] at hx
      | sys _ hi' _ hs =>
        cases hs with
        | writeOk _ h _ _ _ => rw [a7] at h; exact absurd h (by decide)
        | writeErr _ h _ _ => rw [a7] at h; exact absurd h (by decide)
        | readOk _ h _ _ => rw [a7] at h; exact absurd h (by decide)
        | readErr _ h _ _ => rw [a7] at h; exact absurd h (by decide)
        | exit _ =>
          cases rest2 with
          | step hl _ _ => simp [Live, State.emit, State.halt] at hl
          | done _ =>
            rw [a0]
            simp [State.emit, State.halt, State.setReg, State.setPc]

/-- O2-return: `Rel.PartialEquiv`/`Obs.Eq` give `sL.pc = sR.pc` but not *which* pc. A finished,
    non-exiting run of the slice from the call state ends at the return address. Not derivable
    from the existing relational theorems; a unary fact of each side (here a hypothesis). -/
def Returns (B : Code) : Prop :=
  ∀ s m, NoCompiler.Rel.Run B DB (callState s) m → m.exit = none → m.pc = 0x1ff4#64

/-- Whole-program partial equivalence of `C1; B; C2` and `C1; B′; C2` (same layout), from the
    relational certificate of `B ≃ B′` and the instruction identity of `C1`, `C2`. -/
theorem e2e (retL : Returns BL)
    (s l r : State) (hpc : s.pc = 0x1ff0#64) (hlive : s.exit = none)
    (hpre : certB.Pre (callState s))
    (runL : Core.Run (Step PA Perm.top) Live s l) (runR : Core.Run (Step PB Perm.top) Live s r) :
    l.exit = r.exit ∧ l.trace = r.trace := by
  -- C1: identical instruction, identical successor
  cases runL with
  | done h => exact absurd hlive h
  | step _ stL restL =>
  cases runR with
  | done h => exact absurd hlive h
  | step _ stR restR =>
  cases c1_step hpc (by decide) stL
  cases c1_step hpc (by decide) stR
  -- B / B′: split at the first state outside B, then the relational certificate
  obtain ⟨mL, bL, cL⟩ := run_split agreeL restL
  obtain ⟨mR, bR, cR⟩ := run_split agreeR restR
  have entry : RelEntry DB DB (callState s) :=
    ⟨by simpa [callState, State.setPc, State.setReg] using hlive,
     by simp [callState, State.setPc, State.setReg, State.reg, State.upd]; decide,
     by simp [callState, State.setPc, State.setReg, State.reg, State.upd]; decide,
     by simp [callState, State.setPc, State.setReg, State.reg, State.upd]; decide⟩
  obtain ⟨hpcEq, hexit, htrace, hregs, -⟩ :=
    B_equiv (callState s) mL mR rfl entry hpre bL (by simpa [callState, State.setPc] using bR)
  have a0 : mL.reg 10 = mR.reg 10 := hregs 10 (by decide)
  -- C2
  by_cases ex : mL.exit = none
  · have pL := retL s mL bL ex
    have pR : mR.pc = 0x1ff4#64 := hpcEq ▸ pL
    obtain ⟨xL, tL⟩ := c2_run pL ex (by decide) (by decide) cL
    obtain ⟨xR, tR⟩ := c2_run pR (hexit ▸ ex) (by decide) (by decide) cR
    exact ⟨by rw [xL, xR, a0], by rw [tL, tR, htrace, a0]⟩
  · cases cL with
    | step h _ _ => exact absurd h ex
    | done _ =>
    cases cR with
    | step h _ _ => exact absurd h (hexit ▸ ex)
    | done _ => exact ⟨hexit, htrace⟩

end RelTests.E2EToy

/-! Axiom audit (expected: propext, Classical.choice, Quot.sound only). -/
#print axioms RelTests.E2EToy.e2e
