import Person.Conv.FunctionMain
import Person.Conv.Fallback.Lockstep
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The fallback (guard false), with the original requant

`ConvFnMain.Fallback`: from the state the patch hands to `nc_fallback` (`g`: the original's state
after its first instruction `stepA s` but for `t0..t6` and the 104 bytes below the entry `sp`),
the original's body ends as from `stepA s`. Here for any candidate code holding the original's
body and requant (`Same`, e.g. `cRFL`: the `.o` linked against the original requant), with no
condition on the input (`Hyp`, the guard and the shifts are not used), from the lockstep
`Person.Conv.Fallback.Lockstep.lockstep`. Two hypotheses beyond `Fallback`'s:
- `g.regs 0 = (stepA s).regs 0`: the raw `x0` slot, which `Obs` (through `view`'s `aux`) compares
  and `certAlI.obs.Eq` does not; no step writes it (`run_regs0`), so `conv_fn` has it from the
  guard's run;
- `RetLeaves s`: the step after the `ret` at `0x8d4c4` leaves `Drc` (the restored `ra` is the
  caller's), on the original's run.
-/

set_option maxRecDepth 100000

namespace Person.ConvFn
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64
open NoCompiler.Machine NoCompiler.Rel.Replacement
open Person.ConvHot (Drc ec)
open Person.Conv.FinalImage (cLc)
open Person.ConvGuard (codeI eI certAlI stepA stepA_pc)
open Person.Conv.Fallback.Lockstep (Inv R M Zof inRD inPro inRQ lockstep vLeR vLeR_sound allR pcs)
open Person.Generated.Mask.Conv (calls exits)

/-- The original's `ret` at `0x8d4c4`, on its run from `stepA s`, leaves `Drc`. -/
def RetLeaves (s : State) : Prop :=
  ∀ u u1, Core.Steps (stepOf cLc) (inDom Drc) (stepA s) u → u.pc = 0x8d4c4#64 →
    stepOf cLc u u1 → ¬ Drc.mem u1.pc

def outsAl : List Reg := [10, 11, 12, 13, 14, 15, 16, 17, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26,
  27, 1, 2, 3, 4]

theorem obs_outs : certAlI.obs.outs = outsAl := by native_decide
theorem obs_zone : certAlI.obs.zone = 104 := by native_decide

theorem entry_regs : (List.finRange 32).all
    (fun k => !M 0x8d3ec#64 (some k) || k == 0 || outsAl.contains k) = true := by native_decide

theorem abi_le : vLeR abiV (M 0) = true := by native_decide

theorem start_rd : inRD 0x8d3ec#64 = true := by native_decide
theorem start_pro : inPro 0x8d3ec#64 = true := by native_decide
theorem start_call : calls.contains 0x8d3ec#64 = false := by native_decide
theorem start_rq : inRQ 0x8d3ec#64 = false := by native_decide

theorem setReg_regs0 (s : State) (r : Reg) (v : Word) : (s.setReg r v).regs 0 = s.regs 0 := by
  unfold NoCompiler.ISA.RV64.State.setReg
  split
  · rfl
  · rename_i h
    simp only [NoCompiler.ISA.RV64.State.upd]
    rw [ite_eq_right_iff.mpr (fun e => absurd e.symm h)]

theorem stepA_exit (s : State) : (stepA s).exit = s.exit := by
  simp only [stepA, NoCompiler.ISA.RV64.State.setPc]; exact Person.Conv.Fallback.Lockstep.setReg_exit _ _ _

theorem stepA_sp (s : State) : (stepA s).reg 2 = s.reg 2 - 352#64 := by
  have e : (stepA s).reg 2 = evalI .addi (s.reg 2) (BitVec.signExtend 64 0xea0#12) :=
    reg_setReg_self (s := s) (by decide)
  rw [e]; simp only [evalI]; bv_decide

/-- The two runs' start: the original after its first instruction, the fallback's state. -/
theorem start_rel {s g : State} (he : Entry Drc ec s) (hob : certAlI.obs.Eq (s.setPc eI) g (stepA s))
    (h0 : g.regs 0 = (stepA s).regs 0) : Inv (stepA s) ∧ Person.Conv.Fallback.Lockstep.R (stepA s) g := by
  obtain ⟨hpc, hex, htr, hregs, hmem⟩ := hob
  rw [obs_outs] at hregs
  rw [obs_zone] at hmem
  have hpcA := stepA_pc s
  have hinv : Inv (stepA s) := by
    refine ⟨by rw [hpcA]; exact start_rd, ⟨?_, ?_⟩, by rw [stepA_exit]; exact he.live⟩
    · intro h; rw [hpcA, start_call] at h; cases h
    · intro h; rw [hpcA, start_rq] at h; cases h
  have hr : Person.Conv.Fallback.Lockstep.R (stepA s) g := by
    refine ⟨?_, fun _ _ => rfl, ?_, hpc.symm, ?_⟩
    · intro r hr
      cases r with
      | none => rfl
      | some k =>
        rw [hpcA] at hr
        have := List.all_eq_true.mp entry_regs k (List.mem_finRange k)
        simp only [hr, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
        show (stepA s).reg k = g.reg k
        rcases this with h | h
        · subst h; simp [NoCompiler.ISA.RV64.State.reg]
        · exact (hregs k (List.contains_iff_mem.mp h)).symm
    · intro p hz
      apply (hmem p _).symm
      intro hin
      apply hz
      refine ⟨by rw [hpcA]; exact start_pro, ?_⟩
      rw [hpcA, stepA_sp]
      have hin' : (p - (s.reg 2 - 104#64)).toNat < 104 := hin
      have : p - (s.reg 2 - 104#64) < 104#64 := BitVec.lt_def.mpr hin'
      bv_decide
    · show ((stepA s).regs 0, (stepA s).trace, (stepA s).exit) = (g.regs 0, g.trace, g.exit)
      rw [h0, htr, hex]
  exact ⟨hinv, hr⟩

/-- **The fallback with the original's body and requant** (any `Same` code). -/
theorem fallback_same {d : Code} (hd : Person.Conv.Fallback.Lockstep.Same d) :
    ∀ s g, Entry Drc ec s → certAlI.obs.Eq (s.setPc eI) g (stepA s) →
      g.regs 0 = (stepA s).regs 0 → RetLeaves s →
      ∀ s', Core.Run (stepOf cLc) (inDom Drc) (stepA s) s' →
        ∃ g', Core.Run (stepOf d) (inDom Drc) g g' ∧ Obs s s' g' := by
  intro s g he hob h0 hret s' run
  obtain ⟨hinv, hr⟩ := start_rel he hob h0
  have hx : ∀ u u1, Core.Steps (stepOf cLc) (inDom Drc) (stepA s) u → exits.contains u.pc = true →
      stepOf cLc u u1 → ¬ Drc.mem u1.pc := by
    intro u u1 hs hu st
    have : u.pc = 0x8d4c4#64 := by simpa [exits] using hu
    exact hret u u1 hs this st
  obtain ⟨g', hg', ag⟩ := lockstep hd run g hinv hr hx
  exact ⟨g', hg', ⟨fun r h => ag.reg r (vLeR_sound abi_le r h), fun _ _ => rfl,
    fun p _ => ag.mem p id, ag.pc, ag.aux⟩⟩

/-- The candidate program linked against the original requant: `cRF` with the original's
    requant words at `0x8dbf4` (the patch at `0x10e000` as in `cRF`). -/
def cRFL : Code :=
  ⟨0x8d3e8#64, #[Person.Conv.Code.jumpW] ++ cLc.words.extract 1 550 ++
    Array.replicate (Person.RqFastL4.codeR.words.size + 131296 - 35) 0#32 ++ codeI.words⟩

theorem same_cRFL_b : pcs.all (fun p => cRFL.instr p == cLc.instr p) = true := by native_decide

theorem same_cRFL : Person.Conv.Fallback.Lockstep.Same cRFL := by
  intro p hp
  have := List.all_eq_true.mp same_cRFL_b p (List.contains_iff_mem.mp hp)
  simpa using this

/-- `cRFL` differs from `cRF` only in requant. -/
theorem cRFL_cRF : Person.Conv.Code.instrEqDomB cRF cRFL (Person.ConvHot.Dc ++ bodyD) = true := by
  native_decide

/-- **The fallback, `.o` linked against the original requant** (no condition on the input). -/
theorem fallback_orig :
    ∀ s g, Entry Drc ec s → certAlI.obs.Eq (s.setPc eI) g (stepA s) →
      g.regs 0 = (stepA s).regs 0 → RetLeaves s →
      ∀ s', Core.Run (stepOf cLc) (inDom Drc) (stepA s) s' →
        ∃ g', Core.Run (stepOf cRFL) (inDom Drc) g g' ∧ Obs s s' g' :=
  fallback_same same_cRFL

/-! ## `x0`'s raw slot: no step writes it -/

theorem exec_regs0 {i : Instr} {s s1 : State} (h : exec i s = some s1) : s1.regs 0 = s.regs 0 := by
  cases i with
  | jal rd off =>
    simp only [exec, jumpTo] at h
    split at h
    · cases h; exact setReg_regs0 _ _ _
    · cases h
  | jalr rd rs1 off =>
    simp only [exec, jumpTo] at h
    split at h
    · cases h; exact setReg_regs0 _ _ _
    · cases h
  | branch op rs1 rs2 off =>
    simp only [exec, jumpTo] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl
  | load op rd rs1 off =>
    simp only [exec] at h
    split at h
    · cases h; exact setReg_regs0 _ _ _
    · cases h
  | store op rs1 rs2 off =>
    simp only [exec] at h
    split at h
    · cases h; rfl
    · cases h
  | ecall => simp [exec] at h
  | unimp => simp [exec] at h
  | lui | auipc | iop | addiw | shift | shiftw | rop | rwop | uop =>
    simp only [exec, Option.some.injEq] at h
    subst h; exact setReg_regs0 _ _ _

/-- A run of code with no `ecall` in its region leaves `x0`'s raw slot. -/
theorem run_regs0 {c : Code} {D : Dom} {x x' : State}
    (hne : ∀ u : State, D.mem u.pc → c.instr u.pc ≠ some .ecall) (run : Run c D x x') :
    x'.regs 0 = x.regs 0 := by
  induction run with
  | done _ => rfl
  | step hd st _ ih =>
    rw [ih]
    cases st with
    | exec _ _ _ he => exact exec_regs0 he
    | sys _ hi _ _ => exact absurd hi (hne _ hd)

#print axioms fallback_orig
#print axioms run_regs0

end Person.ConvFn
