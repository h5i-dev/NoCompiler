import RelTests.SumTotal
import RelTests.E2EToy
-- Whole-program `C1; B; C2` vs `C1; B'; C2` (same layout) with the return site from the
-- existing typed contracts: `SumTotal.total_equiv` (= `Rel.equiv_of_typed`: typed unary proofs
-- of both functions + the relational certificate) gives, at the function boundary,
--   each side `Spec.Done` (pc = ra, callee-saved registers and sp preserved, post) and
--   `Obs.Eq` (a0, memory outside the zone, pc, exit, trace) between them.
-- The O2 hypothesis of E2EToy (`Returns`) is gone; what remains are the contract
-- preconditions at the call (`Entry`'s sp alignment, the signatures' `Pre`), i.e. the
-- caller's side of the calling convention.
namespace RelTests.E2ETyped
open NoCompiler NoCompiler.Rel RelTests.SumTotal

-- C1 = `jal ra, +32` at 0x11100; C2 = `li a7, 93; ecall` at 0x11104; nops; B at 0x11120.
def ctx : Array (BitVec 32) :=
  #[0x020000ef#32, 0x05d00893#32, 0x00000073#32, 0x00000013#32,
    0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32]
def PA : Code := ⟨0x11100#64, ctx ++ codeL.words⟩
def PB : Code := ⟨0x11100#64, ctx ++ codeR.words⟩

def Live (u : State) : Prop := u.exit = none
def callState (s : State) : State := (s.setReg 1 0x11104#64).setPc 0x11120#64

/-- Inside B's 36 bytes the whole image decodes like the slice (the slice sits 8 words in). -/
theorem agree_range {W B : Code} (hb : B.base = W.base + 32#64) (hw : W.words = ctx ++ B.words)
    (pc : Word) (inside : (pc - B.base).toNat < 36) : W.instr pc = B.instr pc := by
  unfold Code.instr Code.fetch
  have e : (pc - W.base).toNat = (pc - B.base).toNat + 32 := by
    have : pc - W.base = (pc - B.base) + 32#64 := by rw [hb]; bv_omega
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e, hw]
  generalize (pc - B.base).toNat = k at inside ⊢
  have h8 : (k + 32) / 4 = k / 4 + 8 := by omega
  have hm : (k + 32) % 4 = k % 4 := by omega
  simp only [hm, h8]
  split
  · rw [Array.getElem?_append_right (by simp [ctx])]
    simp [ctx]
  · rfl

theorem agreeL : ∀ pc, DL.mem pc → PA.instr pc = codeL.instr pc := fun pc h => by
  apply agree_range rfl rfl
  simpa [DL, Dom.mem, fnL, eL, RelTests.SumTotal.Left.fn_sum, codeL] using h

theorem agreeR : ∀ pc, DR.mem pc → PB.instr pc = codeR.instr pc := fun pc h => by
  apply agree_range rfl rfl
  simpa [DR, Dom.mem, fnR, eR, RelTests.SumTotal.Right.fn_sum_endptr, codeR] using h

theorem c1_step {W : Code} {s t : State} (hpc : s.pc = 0x11100#64)
    (hi : W.instr 0x11100#64 = some (.jal 1 0x000020#21)) (st : Step W Perm.top s t) :
    t = callState s := by
  cases st with
  | exec _ hi' _ hx =>
    rw [hpc, hi] at hi'; cases hi'
    simp only [exec, jumpTo, hpc] at hx
    split at hx
    · cases hx; rfl
    · cases hx
  | sys _ hi' _ _ => rw [hpc, hi] at hi'; cases hi'

/-- `li a7, 93; ecall` at `p`: exit with `a0` (as `E2EToy.c2_run`, at any address). -/
theorem c2_run {W : Code} {m l : State} {p : Word} (hpc : m.pc = p) (live : m.exit = none)
    (h4 : W.instr p = some (.iop .addi 17 0 0x05d#12))
    (h8 : W.instr (p + 4) = some .ecall)
    (run : Core.Run (Step W Perm.top) Live m l) :
    l.exit = some (m.reg 10) ∧ l.trace = m.trace ++ [.exit (m.reg 10)] := by
  have v : evalI .addi (m.reg 0) ((0x05d#12).signExtend 64) = 93#64 := by
    simp [evalI, State.reg]
  cases run with
  | done h => exact absurd live h
  | step _ st1 rest1 =>
    have e1 : ∀ t, Step W Perm.top m t → t = (m.setReg 17 93#64).setPc (p + 4) := by
      intro t st
      cases st with
      | exec _ hi' _ hx =>
        rw [hpc, h4] at hi'; cases hi'
        simp only [exec, hpc] at hx; cases hx; rw [v]
      | sys _ hi' _ _ => rw [hpc, h4] at hi'; cases hi'
    cases e1 _ st1
    have a7 : ((m.setReg 17 93#64).setPc (p + 4)).reg Reg.a7 = 93#64 := by
      simp [State.reg, State.setReg, State.setPc, State.upd, Reg.a7]
    have a0 : ((m.setReg 17 93#64).setPc (p + 4)).reg Reg.a0 = m.reg 10 := by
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

/-- Whole-program partial equivalence. Hypotheses: the program starts at C1 with a live state
    whose sp is 16-byte aligned, and the call state satisfies both signatures' `Pre` (the
    argument registers and the readable buffer). No hypothesis about B's return. -/
theorem e2e (T : Typed.TokEnv) (a b : Typed.Val × Typed.TokFp)
    (s l r : State) (hpc : s.pc = 0x11100#64) (hlive : s.exit = none)
    (hsp : aligned (s.reg Reg.sp) 16)
    (hpL : fnL.sig.Pre T a.1 a.2 (callState s)) (hpR : fnR.sig.Pre T b.1 b.2 (callState s))
    (runL : Core.Run (Step PA Perm.top) Live s l) (runR : Core.Run (Step PB Perm.top) Live s r) :
    l.exit = r.exit ∧ l.trace = r.trace := by
  cases runL with
  | done h => exact absurd hlive h
  | step _ stL restL =>
  cases runR with
  | done h => exact absurd hlive h
  | step _ stR restR =>
  cases c1_step hpc (by decide) stL
  cases c1_step hpc (by decide) stR
  obtain ⟨mL, bL, cL⟩ := E2EToy.run_split agreeL restL
  obtain ⟨mR, bR, cR⟩ := E2EToy.run_split agreeR restR
  have heL : Entry DL eL (callState s) :=
    ⟨rfl, by simpa [callState, State.setPc, State.setReg] using hlive,
     by simp [callState, State.setPc, State.setReg, State.reg, State.upd, DL, fnL,
          RelTests.SumTotal.Left.fn_sum, Dom.mem],
     by simp [callState, State.setPc, State.setReg, State.reg, State.upd]; decide,
     by simpa [callState, State.setPc, State.setReg, State.reg, State.upd, Reg.sp] using hsp⟩
  have heR : Entry DR eR ((callState s).setPc eR) :=
    ⟨rfl, heL.live, by
      simp [callState, State.setPc, State.setReg, State.reg, State.upd, DR, fnR,
        RelTests.SumTotal.Right.fn_sum_endptr, Dom.mem],
     heL.retAligned, heL.sp⟩
  have hcs : (callState s).setPc eR = callState s := rfl
  obtain ⟨-, doneL, -, obs⟩ :=
    total_equiv T (callState s) a b heL hpL (hcs ▸ heR) (hcs ▸ hpR)
  obtain ⟨hpcEq, hexit, htrace, hregs, -⟩ := obs mL mR bL (hcs ▸ bR)
  have a0 : mL.reg 10 = mR.reg 10 := hregs 10 (by decide)
  by_cases ex : mL.exit = none
  · -- O2 from the typed contract: B returns to the caller's ra
    have pL : mL.pc = 0x11104#64 := by
      rcases doneL mL bL with ⟨_, hra, _⟩ | ⟨hx, _⟩
      · rw [hra]; simp [callState, State.setPc, State.setReg, State.reg, State.upd]
      · exact absurd ex hx
    have pR : mR.pc = 0x11104#64 := hpcEq ▸ pL
    obtain ⟨xL, tL⟩ := c2_run pL ex (by decide) (by decide) cL
    obtain ⟨xR, tR⟩ := c2_run pR (hexit ▸ ex) (by decide) (by decide) cR
    exact ⟨by rw [xL, xR, a0], by rw [tL, tR, htrace, a0]⟩
  · cases cL with
    | step h _ _ => exact absurd h ex
    | done _ =>
    cases cR with
    | step h _ _ => exact absurd h (hexit ▸ ex)
    | done _ => exact ⟨hexit, htrace⟩

end RelTests.E2ETyped
-- Axiom audit (expected: propext, Classical.choice, Quot.sound).
#print axioms RelTests.E2ETyped.e2e
