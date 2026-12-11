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

open CallerProvenance CallerPlans

private theorem prefixAtExit {c : Code} {D : Dom} {s t : State} {Post : State → Prop}
    (run : Core.Run (ReplaceCtxRV64.stepOf c) (inDom D) s t)
    (consume : Prefix c D s Post)
    (exit : ∀ u, Post u → ¬ inDom D u) : Post t := by
  obtain ⟨n, counted⟩ := Core.Run.toN run
  obtain ⟨u, m, post, _, _, rest⟩ := consume counted
  cases rest with
  | done => exact post
  | step inside _ _ => exact (exit u post inside).elim

structure QuantizedFrame (s t : State) : Prop where
  pc : t.pc = 0x8de44
  live : t.exit = none
  sp : t.reg 2 = s.reg 2
  frame : ∀ x, 32 ≤ (x - (s.reg 2 - 32)).toNat →
    48 ≤ (x - s.reg 10).toNat → t.mem x = s.mem x

/-- The two writable regions of ConvParamsQuantized, including its nested
padding call and stopping at the final ret. -/
theorem quantized_frame {s a b t : State}
    (entry : s.pc = 0x8dd8c) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (setup : Core.Run (ReplaceCtxRV64.stepOf QuantizedSetup.code) (inDom QuantizedSetup.domain) s a)
    (padding : Core.Run (ReplaceCtxRV64.stepOf RuntimePadding.code) (inDom RuntimePadding.domain) a b)
    (restore : Core.Run (ReplaceCtxRV64.stepOf QuantizedRestore.code) (inDom QuantizedRestore.domain) b t) :
    QuantizedFrame s t := by
  have setupFacts := prefixAtExit setup (quantized_setup entry live link) (fun u post => by
    have hp := post.pc
    intro inside
    have hd := inside.1
    rw [hp] at hd
    exact (by decide : ¬ QuantizedSetup.domain.mem _) hd)
  have paddingFacts := prefixAtExit padding (runtime_padding setupFacts.pc setupFacts.live
    (by rw [setupFacts.link]; decide)) (fun u post => by
    have hp := post.pc.trans setupFacts.link
    intro inside
    have hd := inside.1
    rw [hp] at hd
    exact (by decide : ¬ RuntimePadding.domain.mem _) hd)
  have restoreFacts := prefixAtExit restore (quantized_restore (paddingFacts.pc.trans setupFacts.link)
    paddingFacts.live (by
      rw [paddingFacts.link, setupFacts.link]
      decide)) (fun u post => by
    have hp := post.pc
    intro inside
    have hd := inside.1
    rw [hp] at hd
    exact (by decide : ¬ QuantizedRestore.domain.mem _) hd)
  refine ⟨restoreFacts.pc, restoreFacts.live, ?_, ?_⟩
  · rw [restoreFacts.sp, paddingFacts.sp, setupFacts.sp]
    bv_omega
  · intro x stack dest
    rw [restoreFacts.frame x (by rwa [paddingFacts.out, setupFacts.out]), paddingFacts.mem,
      setupFacts.frame x stack dest]

theorem QuantizedFrame.keepsWindow {s t : State}
    (proof : QuantizedFrame s t) (out : s.reg 10 = s.reg 2 + 192) : KeepsWindow s t := by
  refine ⟨proof.sp, ?_⟩
  intro i hi
  apply proof.frame
  · have idx : (BitVec.ofNat 64 i).toNat < 16 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact hi
    bv_omega
  · rw [out]
    have idx : (BitVec.ofNat 64 i).toNat < 16 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact hi
    bv_omega

#print axioms quantized_frame
#print axioms QuantizedFrame.keepsWindow

private noncomputable def fastFileL (i : Nat) : Option UInt8 :=
  if i < Person.Orig.origSize then getP 17 Person.Orig.origTree i else none

private noncomputable def fastFileP (i : Nat) : Option UInt8 :=
  if 0x238 ≤ i ∧ i < 0x238 + 56 then Person.ConvHot.phdrBytes[i - 0x238]?
  else fastFileL i

private def fastByte (elf : NoCompiler.Deployment.Elf) (file : Nat → Option UInt8)
    (a : Word) : Option Byte :=
  match elf.segmentAt a with
  | none => none
  | some seg =>
    let lead := seg.address % elf.page.size
    let offset := seg.fileOffset - lead + (a.toNat - seg.pageStart elf.page)
    if seg.fileSize != 0 && (seg.fileSize == seg.memorySize || offset < seg.fileOffset + seg.fileSize)
    then some (BitVec.ofNat 8 ((file offset).getD 0).toNat)
    else some 0

private theorem byteL (a : Word) :
    Person.Orig.elfL.byte a = fastByte Person.Orig.elfL fastFileL a := by
  have file (i : Nat) : Person.Orig.elfL.bytes.data[i]? = fastFileL i :=
    treeBytes_get _ _ _ _
  simp only [NoCompiler.Deployment.Elf.byte, fastByte, file]
  rfl

private theorem byteP (a : Word) :
    Person.ConvHot.elfP.byte a = fastByte Person.ConvHot.elfP fastFileP a := by
  have file (i : Nat) : Person.ConvHot.elfP.bytes.data[i]? = fastFileP i := by
    rw [Person.ConvHot.getP0]
    unfold fastFileP
    split
    · rfl
    · exact treeBytes_get _ _ _ _
  simp only [NoCompiler.Deployment.Elf.byte, fastByte, file]
  rfl

/-- The linked MicroInterpreterContext vtable address point and its two
slots used by ConvEval. Each byte is checked in the file-backed load segment. -/
theorem context_vtable_slots :
    (NoCompiler.readLE (fun a => (Person.Orig.elfL.byte a).getD 0) 0x60d98 8 = 0x89670) ∧
    (NoCompiler.readLE (fun a => (Person.Orig.elfL.byte a).getD 0) 0x60dc0 8 = 0x896e0) ∧
    (NoCompiler.readLE (fun a => (Person.ConvHot.elfP.byte a).getD 0) 0x60d98 8 = 0x89670) ∧
    (NoCompiler.readLE (fun a => (Person.ConvHot.elfP.byte a).getD 0) 0x60dc0 8 = 0x896e0) := by
  rw [show Person.Orig.elfL.byte = fastByte Person.Orig.elfL fastFileL from funext byteL,
    show Person.ConvHot.elfP.byte = fastByte Person.ConvHot.elfP fastFileP from funext byteP]
  decide +kernel

/-- Both linked slots are in a read-only load mapping. The process still
needs a live MicroInterpreterContext object pointing to this address point. -/
theorem context_vtable_readOnly :
    (List.range 8).all (fun k =>
      [0x60d98#64, 0x60dc0#64].all (fun a =>
        [Person.Orig.elfL, Person.ConvHot.elfP].all (fun elf =>
          elf.readable (a + BitVec.ofNat 64 k) && !elf.writable (a + BitVec.ofNat 64 k)))) = true := by
  decide +kernel

#print axioms context_vtable_readOnly
#print axioms context_vtable_slots
#print axioms prefix_step_frame
#print axioms process_prefix_frame
end PersonScan.ConvEvalFrame
