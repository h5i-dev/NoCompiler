import PersonScan.CallerProvenance
import NoCompiler.Rel.Replacement.Mixed.DeadStackScan

/-! Local instructions in ConvEval preserve its caller's save window.
Helper calls may use their own frames and are composed as separate runs. -/
namespace PersonScan.ConvEvalFrame
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

private def safeWrite : Instr → Bool
  | .ecall => false
  | .store op base _ off => base == 2 && decide (off.toNat + op.width ≤ 304)
  | _ => true

private noncomputable def check (pc : Word) : Bool :=
  decide (¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc) &&
    match fetchG Person.Orig.getL 0x8341c pc with
    | some (.ordinary, raw) =>
      match RV64Mixed.decodeFetched (.ordinary, raw) with
      | some (.integer i) => spStep (.integer i) == some 0 && safeWrite i
      | _ => false
    | _ => false

def PrefixPC (pc : Word) : Prop :=
  ∃ k < 312, pc = 0x8b900#64 + BitVec.ofNat 64 (4*k)

private theorem checked :
    (List.range 312).all (fun k => check (0x8b900#64 + BitVec.ofNat 64 (4*k))) =
      true := by decide +kernel

/-- Eval tensor lookup, scratch lookup, type names and runtime padding. The
two virtual-call stubs are included only through their outgoing jump. -/
def helperSlices : List (Word × Nat) :=
  [(0x9097c, 19), (0x88070, 8), (0x89670, 4), (0x896e0, 9), (0x87fdc, 10), (0x90a14, 7)]

def HelperPC (pc : Word) : Prop :=
  ∃ r ∈ helperSlices, ∃ k < r.2, pc = r.1 + BitVec.ofNat 64 (4*k)

private theorem helpersChecked :
    helperSlices.all (fun r =>
      (List.range r.2).all (fun k => check (r.1 + BitVec.ofNat 64 (4*k)))) = true := by
  decide +kernel

private theorem checkAt {pc : Word} (inside : PrefixPC pc ∨ HelperPC pc) : check pc = true := by
  rcases inside with ⟨k, hi, rfl⟩ | ⟨r, member, k, hi, rfl⟩
  · exact List.all_eq_true.mp checked k (List.mem_range.mpr hi)
  · exact List.all_eq_true.mp (List.all_eq_true.mp helpersChecked r member) k (List.mem_range.mpr hi)

private theorem localInstruction {pc : Word} (ker : check pc = true) :
    ∃ raw i, Person.Orig.imgL.fetch pc = some (.ordinary, raw) ∧
      Person.ConvHot.imgR.fetch pc = some (.ordinary, raw) ∧
      RV64Mixed.decodeFetched (.ordinary, raw) = some (.integer i) ∧
      spStep (.integer i) = some 0 ∧ safeWrite i = true := by
  unfold check at ker
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ker
  obtain ⟨zones, word⟩ := ker
  split at word
  · rename_i raw fetched
    split at word
    · rename_i i decoded
      simp only [Bool.and_eq_true, beq_iff_eq] at word
      have orig : Person.Orig.imgL.fetch pc = some (.ordinary, raw) := by
        rw [Person.Orig.fetchL]
        exact fetched
      exact ⟨raw, i, orig, (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans orig,
        decoded, word.1, word.2⟩
    · contradiction
  · contradiction

private theorem mixedIntegerMem {i : Instr} {s t : State}
    (run : RV64Mixed.execInteger .ordinary i s = some t) :
    t.mem = s.mem ∨ ∃ op base src off, i = .store op base src off ∧
      t.mem = writeLE s.mem (ea s base off) (s.reg src).toNat op.width := by
  cases i <;> simp only [RV64Mixed.execInteger] at run
  case jal =>
    split at run <;> cases run
    exact .inl (by simp only [State.setPc_mem, State.setReg_mem])
  case jalr =>
    split at run <;> cases run
    exact .inl (by simp only [State.setPc_mem, State.setReg_mem])
  case branch =>
    split at run
    · split at run <;> cases run
      exact .inl rfl
    · cases run
      exact .inl rfl
  all_goals
    obtain ⟨u, step, rfl⟩ := Option.map_eq_some_iff.mp run
    simpa only [State.setPc_mem] using NoCompiler.exec_frame step

def KeepsWindow (s t : State) : Prop :=
  t.reg 2 = s.reg 2 ∧
    ∀ i < 16, t.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
      s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i)

theorem KeepsWindow.trans {s t u : State} (h : KeepsWindow s t) (g : KeepsWindow t u) :
    KeepsWindow s u := by
  refine ⟨g.1.trans h.1, ?_⟩
  intro i hi
  have frame := g.2 i hi
  rw [h.1] at frame
  exact frame.trans (h.2 i hi)

/-- Both linked images preserve sp and the whole save window at each local
instruction, including the instruction entering a helper call. -/
theorem prefix_step_frame {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (inside : PrefixPC s.integer.pc ∨ HelperPC s.integer.pc) (step : RV64Mixed.Step img P s t) :
    KeepsWindow s.integer t.integer := by
  obtain ⟨word, instr, left, right, decoder, sp, write⟩ := localInstruction (checkAt inside)
  have fetched : img.fetch s.integer.pc = some (.ordinary, word) := by
    rcases image with rfl | rfl
    · exact left
    · exact right
  cases step with
  | @exec raw op read decoded _ _ effect =>
    have rawEq := Option.some.inj (read.symm.trans fetched)
    subst raw
    have opEq := Option.some.inj (decoded.symm.trans decoder)
    subst op
    refine ⟨(spStep_sound effect sp).trans (BitVec.add_zero _), ?_⟩
    have intStep : RV64Mixed.execInteger .ordinary instr s.integer = some t.integer := by
      simp only [RV64Mixed.exec, Option.map_eq_some_iff] at effect
      obtain ⟨u, code, rfl⟩ := effect
      exact code
    rcases mixedIntegerMem intStep with same | ⟨op, base, src, off, rfl, changed⟩
    · intro i _
      rw [same]
    · simp only [safeWrite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at write
      obtain ⟨rfl, finish⟩ := write
      intro i hi
      rw [changed]
      apply Shared.writeLE_other
      have positive : off.msb = false := by
        apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
        change 2 * off.toNat < 4096
        omega
      have offset : off.signExtend 64 = BitVec.ofNat 64 off.toNat := by
        rw [BitVec.signExtend_eq_setWidth_of_msb_false positive, BitVec.ofNat_toNat]
      have adr : ea s.integer 2 off = s.integer.reg 2 + BitVec.ofNat 64 off.toNat := by
        unfold ea
        rw [offset]
      rw [adr]
      have dist : s.integer.reg 2 + 304 + BitVec.ofNat 64 i -
          (s.integer.reg 2 + BitVec.ofNat 64 off.toNat) =
          BitVec.ofNat 64 (304 + i - off.toNat) := by
        rw [← BitVec.ofNat_sub_ofNat_of_le (304+i) off.toNat (by have := off.isLt; omega)
          (by omega), BitVec.ofNat_add]
        bv_omega
      rw [dist, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega

/-- A concrete process segment confined to the checked code has the frame
even when it traverses helper calls and returns. A path that goes to a
different virtual target or to a helper that writes requires its own
verified summary. -/
theorem process_prefix_frame {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (path : Core.Steps (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => PrefixPC c.cpu.integer.pc ∨ HelperPC c.cpu.integer.pc) s t) :
    KeepsWindow s.cpu.integer t.cpu.integer := by
  induction path with
  | refl => exact ⟨rfl, fun _ _ => rfl⟩
  | @step a b _ inside first rest ih =>
    obtain ⟨raw, i, original, candidate, decoded, _, safe⟩ := localInstruction (checkAt inside)
    have ordinary : img.fetch a.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
      have noCall : raw ≠ 0x00000073 := by
        intro eq
        subst raw
        have instr := Option.some.inj (decoded.symm.trans (show
          RV64Mixed.decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) from rfl))
        cases instr
        simp [safeWrite] at safe
      have fetch : img.fetch a.cpu.integer.pc = some (.ordinary, raw) := by
        rcases image with rfl | rfl
        · exact original
        · exact candidate
      rw [fetch]
      intro eq
      exact noCall (Prod.mk.inj (Option.some.inj eq)).2
    have hardware := (LinuxProcess.hardware_projection ordinary first).1
    exact (prefix_step_frame image inside hardware).trans ih

#print axioms prefix_step_frame
#print axioms process_prefix_frame
end PersonScan.ConvEvalFrame
