import Person.Program.Caller.Provenance
import NoCompiler.Deployment.RV64.Liveness.DeadStackScan
open NoCompiler.ISA.RV64.Rel

/-! # ConvEval's local frame and libc's `memcpy` steps

Local instructions in ConvEval preserve its caller's save window (`safeWrite`); helper calls may use
their own frames and are composed as separate runs. libc's `memcpy` region as ConvEval calls it:
its steps keep `sp` and write only within the supplied bound (`memcpy_frame`), the prologue and
epilogue cancel (`memcpy_restore_sp`), the peel and tail iterations. -/

namespace Person.Program.Tensor.EvalFrame
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

private def safeWrite : Instr → Bool
  | .ecall => false
  | .store op base _ off => base == 2 && decide (off.toNat + op.width ≤ 304)
  | _ => true

private noncomputable def check (pc : Word) : Bool :=
  decide (¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc) &&
    match fetchG Person.Program.Original.getL 0x8341c pc with
    | some (.ordinary, raw) =>
      match NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, raw) with
      | some (.integer i) => spStep (.integer i) == some 0 && safeWrite i
      | _ => false
    | _ => false

def PrefixPC (pc : Word) : Prop :=
  ∃ k < 312, pc = 0x8b900#64 + BitVec.ofNat 64 (4*k)

theorem checked :
    (List.range 312).all (fun k => check (0x8b900#64 + BitVec.ofNat 64 (4*k))) =
      true := by decide +kernel

/-- Eval tensor lookup, scratch lookup, type names and runtime padding. The
two virtual-call stubs are included only through their outgoing jump. -/
def helperSlices : List (Word × Nat) :=
  [(0x9097c, 19), (0x88070, 8), (0x89670, 4), (0x896e0, 9), (0x87fdc, 10), (0x90a14, 7), (0x8de44, 1), (0x90a00, 1), (0x90a10, 1)]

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
    ∃ raw i, Person.Program.Original.imgL.fetch pc = some (.ordinary, raw) ∧
      Person.ConvHot.imgR.fetch pc = some (.ordinary, raw) ∧
      NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, raw) = some (.integer i) ∧
      spStep (.integer i) = some 0 ∧ safeWrite i = true := by
  unfold check at ker
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ker
  obtain ⟨zones, word⟩ := ker
  split at word
  · rename_i raw fetched
    split at word
    · rename_i i decoded
      simp only [Bool.and_eq_true, beq_iff_eq] at word
      have orig : Person.Program.Original.imgL.fetch pc = some (.ordinary, raw) := by
        rw [Person.Program.Original.fetchL]
        exact fetched
      exact ⟨raw, i, orig, (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans orig,
        decoded, word.1, word.2⟩
    · contradiction
  · contradiction

private theorem mixedIntegerMem {w : NoCompiler.ISA.RV64.Mixed.Width} {i : Instr} {s t : State}
    (run : NoCompiler.ISA.RV64.Mixed.execInteger w i s = some t) :
    t.mem = s.mem ∨ ∃ op base src off, i = .store op base src off ∧
      t.mem = writeLE s.mem (ea s base off) (s.reg src).toNat op.width := by
  cases i <;> simp only [NoCompiler.ISA.RV64.Mixed.execInteger] at run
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

/-- Every local operation stays inside the ConvEval frame below the two
save slots. The frame theorem applies to every byte outside that range. -/
theorem prefix_step_footprint {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (inside : PrefixPC s.integer.pc ∨ HelperPC s.integer.pc) (step : NoCompiler.ISA.RV64.Mixed.Step img P s t) :
    t.integer.reg 2 = s.integer.reg 2 ∧
      ∀ x, 304 ≤ (x - s.integer.reg 2).toNat →
        t.integer.mem x = s.integer.mem x := by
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
    have intStep : NoCompiler.ISA.RV64.Mixed.execInteger .ordinary instr s.integer = some t.integer := by
      simp only [NoCompiler.ISA.RV64.Mixed.exec, Option.map_eq_some_iff] at effect
      obtain ⟨u, code, rfl⟩ := effect
      exact code
    rcases mixedIntegerMem intStep with same | ⟨op, base, src, off, rfl, changed⟩
    · intro x _
      rw [same]
    · simp only [safeWrite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at write
      obtain ⟨rfl, finish⟩ := write
      intro x outside
      rw [changed]
      apply Machine.writeLE_other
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
      have small : (BitVec.ofNat 64 off.toNat).toNat = off.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := off.isLt; omega)]
      have dist : x - (s.integer.reg 2 + BitVec.ofNat 64 off.toNat) =
          (x - s.integer.reg 2) - BitVec.ofNat 64 off.toNat := by bv_omega
      rw [dist]
      bv_omega

theorem prefix_step_frame {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (inside : PrefixPC s.integer.pc ∨ HelperPC s.integer.pc) (step : NoCompiler.ISA.RV64.Mixed.Step img P s t) :
    KeepsWindow s.integer t.integer := by
  obtain ⟨same, frame⟩ := prefix_step_footprint image inside step
  refine ⟨same, ?_⟩
  intro i hi
  apply frame
  have index : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  bv_omega

/-- A concrete process segment confined to the checked code has the frame
even when it traverses helper calls and returns. A path that goes to a
different virtual target or to a helper that writes requires its own
verified summary. -/
theorem process_prefix_footprint {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (path : Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => PrefixPC c.cpu.integer.pc ∨ HelperPC c.cpu.integer.pc) s t) :
    t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      ∀ x, 304 ≤ (x - s.cpu.integer.reg 2).toNat →
        t.cpu.integer.mem x = s.cpu.integer.mem x := by
  induction path with
  | refl => exact ⟨rfl, fun _ _ => rfl⟩
  | @step a b _ inside first rest ih =>
    obtain ⟨raw, i, original, candidate, decoded, _, safe⟩ := localInstruction (checkAt inside)
    have ordinary : img.fetch a.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
      have noCall : raw ≠ 0x00000073 := by
        intro eq
        subst raw
        have instr := Option.some.inj (decoded.symm.trans (show
          NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) from rfl))
        cases instr
        simp [safeWrite] at safe
      have fetch : img.fetch a.cpu.integer.pc = some (.ordinary, raw) := by
        rcases image with rfl | rfl
        · exact original
        · exact candidate
      rw [fetch]
      intro eq
      exact noCall (Prod.mk.inj (Option.some.inj eq)).2
    have hardware := (NoCompiler.Deployment.Linux.hardware_projection ordinary first).1
    obtain ⟨same, frame⟩ := prefix_step_footprint image inside hardware
    refine ⟨ih.1.trans same, ?_⟩
    intro x outside
    exact (ih.2 x (by rwa [same])).trans (frame x outside)

theorem process_prefix_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (path : Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => PrefixPC c.cpu.integer.pc ∨ HelperPC c.cpu.integer.pc) s t) :
    KeepsWindow s.cpu.integer t.cpu.integer := by
  obtain ⟨same, frame⟩ := process_prefix_footprint image path
  refine ⟨same, ?_⟩
  intro i hi
  apply frame
  have index : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  bv_omega

/-- The actual libc memcpy entry and both forward word-copy callees. -/
def memcpyPCs : List Word :=
  [0xc9a28, 0xc9a2a, 0xc9a2c, 0xc9a2e, 0xc9a30, 0xc9a32, 0xc9a34, 0xc9a36,
   0xc9a38, 0xc9a3a, 0xc9a3c, 0xc9a40, 0xc9a44, 0xc9a46, 0xc9a4a, 0xc9a4c,
   0xc9a50, 0xc9a52, 0xc9a56, 0xc9a58, 0xc9a5a, 0xc9a5e, 0xc9a62, 0xc9a66,
   0xc9a6a, 0xc9a6e, 0xc9a70, 0xc9a72, 0xc9a74, 0xc9a78, 0xc9a7c, 0xc9a7e,
   0xc9a82, 0xc9a84, 0xc9a86, 0xc9a88, 0xc9a8c, 0xc9a8e, 0xc9a90, 0xc9a94,
   0xc9a96, 0xc9a9a, 0xc9a9e, 0xc9aa2, 0xc9aa4, 0xc9aa6, 0xc9aa8, 0xc9aaa,
   0xc9aac, 0xc9aae, 0xc9ab0, 0xc9ab2, 0xc9ab6, 0xc9ab8, 0xc9aba, 0xca9e8,
   0xca9ec, 0xca9f0, 0xca9f4, 0xca9f6, 0xca9f8, 0xca9fa, 0xca9fc, 0xca9fe,
   0xcaa00, 0xcaa04, 0xcaa06, 0xcaa08, 0xcaa0c, 0xcaa10, 0xcaa12, 0xcaa14,
   0xcaa18, 0xcaa1c, 0xcaa20, 0xcaa24, 0xcaa26, 0xcaa28, 0xcaa2c, 0xcaa30,
   0xcaa34, 0xcaa38, 0xcaa3a, 0xcaa3c, 0xcaa40, 0xcaa44, 0xcaa46, 0xcaa48,
   0xcaa4c, 0xcaa4e, 0xcaa52, 0xcaa56, 0xcaa58, 0xcaa5a, 0xcaa5e, 0xcaa62,
   0xcaa64, 0xcaa66, 0xcaa68, 0xcaa6a, 0xcaa6c, 0xcaa6e, 0xcaa70, 0xcaa72,
   0xcaa74, 0xcaa78, 0xcaa7a, 0xcaa7e, 0xcaa82, 0xcaa84, 0xcaa86, 0xcaa88,
   0xcaa8c, 0xcaa90, 0xcaa92, 0xcaa94, 0xcaa98, 0xcaa9a, 0xcaa9c, 0xcaaa0,
   0xcaaa2, 0xcaaa4, 0xcaaa6, 0xcaaaa, 0xcaaac, 0xcaaae, 0xcaab0, 0xcaab4,
   0xcaab6, 0xcaab8, 0xcaabc, 0xcaabe, 0xcaac0, 0xcaac2, 0xcaac6, 0xcaac8,
   0xcaacc, 0xcaace, 0xcaad2, 0xcaad6, 0xcaada, 0xcaade, 0xcaae2, 0xcaae4,
   0xcaae8, 0xcaaea, 0xcaaee, 0xcaaf0, 0xcaaf4, 0xcaaf6, 0xcaafa, 0xcaafc,
   0xcaafe, 0xcab00, 0xcab02, 0xcab04, 0xcab06, 0xcab0a, 0xcab0e, 0xcab10,
   0xcab12, 0xcab14, 0xcab18, 0xcab1c, 0xcab1e, 0xcab20, 0xcab24, 0xcab26,
   0xcab2a, 0xcab2e, 0xcab32, 0xcab36, 0xcab3a, 0xcab3c, 0xcab40, 0xcab44,
   0xcab46, 0xcab4a, 0xcab4e, 0xcab52, 0xcab56, 0xcab5a, 0xcab5e, 0xcab62,
   0xcab66, 0xcab6a, 0xcab6e, 0xcab72, 0xcab76, 0xcab7a, 0xcab7e, 0xcab80,
   0xcab84, 0xcab86, 0xcab8a, 0xcab8c, 0xcab90, 0xcab94, 0xcab96, 0xcab98,
   0xcab9a, 0xcab9e, 0xcaba0, 0xcaba4, 0xcaba6, 0xcabaa, 0xcabac, 0xcabae,
   0xcabb2, 0xcabb4, 0xcabb6, 0xcabb8, 0xcabbc, 0xcabc0, 0xcabc2, 0xcabc6]

private def memcpyStores : List (Word × (Reg × BitVec 12 × Nat)) :=
  [(0xc9a2a, (2, 32, 8)), (0xc9a2c, (2, 16, 8)), (0xc9a2e, (2, 40, 8)),
   (0xc9a30, (2, 24, 8)), (0xc9a32, (2, 8, 8)), (0xc9a5a, (14, -1, 1)),
   (0xc9a9a, (13, 0, 1)), (0xcaa10, (10, 0, 8)), (0xcaa18, (13, 0, 8)),
   (0xcaa24, (10, 0, 8)), (0xcaa2c, (13, 0, 8)), (0xcaa38, (10, 0, 8)),
   (0xcaa40, (13, 0, 8)), (0xcaa56, (10, 0, 8)), (0xcaa5e, (13, 0, 8)),
   (0xcaa64, (10, 0, 8)), (0xcab10, (10, 0, 8)), (0xcab3a, (10, 0, 8)),
   (0xcab4e, (29, 0, 8)), (0xcab66, (10, 0, 8)), (0xcab80, (29, 0, 8)),
   (0xcab96, (10, 0, 8))]

private def storeShape : Instr → Option (Reg × BitVec 12 × Nat)
  | .store op base _ off => some (base, off, op.width)
  | _ => none

def memcpySpDelta (pc : Word) : Word :=
  if pc = 0xc9a28 then -48 else if pc = 0xc9aae then 48 else 0

private noncomputable def checkMemcpy (pc : Word) : Bool :=
  decide (¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc) &&
    match fetchG Person.Program.Original.getL 0x8341c pc with
    | some raw =>
      match NoCompiler.ISA.RV64.Mixed.decodeFetched raw with
      | some (.integer i) =>
        i != .ecall && (storeShape i == (memcpyStores.lookup pc)) &&
          spStep (.integer i) == some (memcpySpDelta pc)
      | _ => false
    | none => false

private theorem memcpyChecked :
    memcpyPCs.all checkMemcpy = true := by decide +kernel

/-- The store operands recovered from the two final ELF files, including the
compressed stores and both forward word-copy routines. -/
theorem memcpyStoreOperands {pc : Word} (inside : pc ∈ memcpyPCs) :
    ∃ raw i, Person.Program.Original.imgL.fetch pc = some raw ∧ Person.ConvHot.imgR.fetch pc = some raw ∧
      NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some (.integer i) ∧ i ≠ .ecall ∧
      storeShape i = memcpyStores.lookup pc ∧ spStep (.integer i) = some (memcpySpDelta pc) := by
  have h := List.all_eq_true.mp memcpyChecked pc inside
  unfold checkMemcpy at h
  obtain ⟨zones, decoded⟩ := Bool.and_eq_true_iff.mp h
  have zs := of_decide_eq_true zones
  split at decoded
  · rename_i raw fetch
    split at decoded
    · rename_i i instr
      have left : Person.Program.Original.imgL.fetch pc = some raw := by rw [Person.Program.Original.fetchL, fetch]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at decoded
      exact ⟨raw, i, left, (Person.ConvHot.hfetch _ zs.1 zs.2).symm.trans left,
        instr, decoded.1.1, decoded.1.2, decoded.2⟩
    · contradiction
  · contradiction

/-- Local obligation for a memcpy loop invariant. Addresses are checked
against the actual base register and displacement chosen by the ELF. -/
def MemcpyWriteWithin (writes : Word → Prop) (s : State) : Prop :=
  ∀ base off size, memcpyStores.lookup s.pc = some (base, off, size) →
    ∀ k < size, writes (ea s base off + BitVec.ofNat 64 k)

def MemcpyPC (pc : Word) : Prop := pc ∈ memcpyPCs

def isMemcpyPC (pc : Word) : Bool := memcpyPCs.contains pc

theorem isMemcpyPC_sound {pc : Word} (checked : isMemcpyPC pc = true) : MemcpyPC pc :=
  List.contains_iff_mem.mp checked

private theorem memcpy_fetch {img : NoCompiler.ISA.RV64.Mixed.Image} {pc : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) (inside : MemcpyPC pc) :
    ∃ raw op, img.fetch pc = some raw ∧ NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some (.integer op) ∧
      op ≠ .ecall ∧ storeShape op = memcpyStores.lookup pc := by
  obtain ⟨raw, op, left, right, decoded, noCall, shape, _⟩ := memcpyStoreOperands inside
  exact ⟨raw, op, image.elim (fun h => h.symm ▸ left) (fun h => h.symm ▸ right),
    decoded, noCall, shape⟩

theorem memcpy_hardware {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {a b : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (inside : MemcpyPC a.cpu.integer.pc)
    (step : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) a b) :
    NoCompiler.ISA.RV64.Mixed.Step img Perm.top a.cpu b.cpu := by
  obtain ⟨raw, _, fetch, decoded, noCall, _⟩ := memcpy_fetch image inside
  have ordinary : img.fetch a.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    intro ecall
    have same := Option.some.inj (fetch.symm.trans ecall)
    rw [same] at decoded
    exact noCall ((Option.some.inj ((show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00000073) =
      some (.integer .ecall) from rfl).symm.trans decoded)).symm |> NoCompiler.ISA.RV64.Mixed.Operation.integer.inj)
  exact (NoCompiler.Deployment.Linux.hardware_projection ordinary step).1

private theorem memcpy_step_frame {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b : NoCompiler.ISA.RV64.Mixed.State}
    {writes : Word → Prop} (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (inside : MemcpyPC a.integer.pc) (effectBound : MemcpyWriteWithin writes a.integer)
    (hardware : NoCompiler.ISA.RV64.Mixed.Step img P a b) {x : Word} (outside : ¬ writes x) :
    b.integer.mem x = a.integer.mem x := by
  obtain ⟨raw, op, fetch, decoded, _, shape⟩ := memcpy_fetch image inside
  cases hardware with
  | @exec code instr read decoder _ _ effect =>
    have rawEq := Option.some.inj (read.symm.trans fetch)
    subst code
    have opEq := Option.some.inj (decoder.symm.trans decoded)
    subst instr
    have intStep : NoCompiler.ISA.RV64.Mixed.execInteger raw.1 op a.integer = some b.integer := by
      simp only [NoCompiler.ISA.RV64.Mixed.exec, Option.map_eq_some_iff] at effect
      obtain ⟨u, code, eq⟩ := effect
      exact congrArg NoCompiler.ISA.RV64.Mixed.State.integer eq ▸ code
    rcases mixedIntegerMem intStep with same | ⟨store, base, src, off, rfl, changed⟩
    · rw [same]
    · rw [changed]
      apply Machine.writeLE_other
      apply Nat.le_of_not_lt
      intro idx
      apply outside
      have addr := effectBound base off store.width shape.symm _ idx
      have e : ea a.integer base off +
          BitVec.ofNat 64 (x - ea a.integer base off).toNat = x := by
        rw [BitVec.ofNat_toNat]
        bv_omega
      rwa [e] at addr

theorem memcpy_hardware_frame {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {writes : Word → Prop} (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (path : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img P)
      (fun c => MemcpyPC c.integer.pc ∧ MemcpyWriteWithin writes c.integer) s t) :
    ∀ x, ¬ writes x → t.integer.mem x = s.integer.mem x := by
  intro x outside
  induction path with
  | refl => rfl
  | step conditions one _ ih =>
    exact ih.trans (memcpy_step_frame image conditions.1 conditions.2 one outside)

/-- Transports the supplied write bound across the real mixed-width memcpy
region. The bound is required only at store instructions along this run. -/
theorem memcpy_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {writes : Word → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (path : Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => MemcpyPC c.cpu.integer.pc ∧ MemcpyWriteWithin writes c.cpu.integer) s t) :
    ∀ x, ¬ writes x → t.cpu.integer.mem x = s.cpu.integer.mem x := by
  intro x outside
  induction path with
  | refl => rfl
  | step conditions one _ ih =>
    exact ih.trans (memcpy_step_frame image conditions.1 conditions.2
      (memcpy_hardware image conditions.1 one) outside)

theorem memcpy_process_run {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {inside : NoCompiler.ISA.RV64.Mixed.State → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (supported : ∀ a, inside a → MemcpyPC a.integer.pc)
    (path : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inside c.cpu) s t) :
    Core.Run (NoCompiler.ISA.RV64.Mixed.Step img Perm.top) inside s.cpu t.cpu := by
  induction path with
  | done last => exact .done last
  | step localPc first _ ih =>
    exact .step localPc (memcpy_hardware image (supported _ localPc) first) ih

/-- The prologue and final pop are the only stack-pointer updates in the
real linked memcpy and its two callees. -/
theorem memcpy_step_sp {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (inside : MemcpyPC a.integer.pc) (step : NoCompiler.ISA.RV64.Mixed.Step img P a b) :
    b.integer.reg 2 = a.integer.reg 2 + memcpySpDelta a.integer.pc := by
  obtain ⟨raw, op, left, right, decoded, _, _, delta⟩ := memcpyStoreOperands inside
  have fetch : img.fetch a.integer.pc = some raw := by
    rcases image with rfl | rfl
    · exact left
    · exact right
  cases step with
  | @exec code instr read decoder _ _ effect =>
    have rawEq := Option.some.inj (read.symm.trans fetch)
    subst code
    have opEq := Option.some.inj (decoder.symm.trans decoded)
    subst instr
    exact spStep_sound effect delta

/-- The mixed-width body between the stack allocation and pop keeps sp,
including through either word-copy callee. -/
theorem memcpy_body_sp {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (body : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img P)
      (fun s => MemcpyPC s.integer.pc ∧ s.integer.pc ≠ 0xc9a28 ∧ s.integer.pc ≠ 0xc9aae)
      a b) :
    b.integer.reg 2 = a.integer.reg 2 := by
  induction body with
  | refl => rfl
  | @step first later _ premises step _ ih =>
    obtain ⟨localPc, noEntry, noPop⟩ := premises
    have stack := memcpy_step_sp image localPc step
    simp only [memcpySpDelta, noEntry, noPop, ite_false] at stack
    have unchanged : later.integer.reg 2 = first.integer.reg 2 := by bv_omega
    exact ih.trans unchanged

/-- The real memcpy prologue and epilogue cancel. The caller supplies the
two phase boundaries of the same path. -/
theorem memcpy_restore_sp {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b c d : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : a.integer.pc = 0xc9a28) (pop : c.integer.pc = 0xc9aae)
    (push : NoCompiler.ISA.RV64.Mixed.Step img P a b)
    (body : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img P)
      (fun s => MemcpyPC s.integer.pc ∧ s.integer.pc ≠ 0xc9a28 ∧ s.integer.pc ≠ 0xc9aae)
      b c)
    (restore : NoCompiler.ISA.RV64.Mixed.Step img P c d) :
    d.integer.reg 2 = a.integer.reg 2 := by
  have start := memcpy_step_sp image (show MemcpyPC a.integer.pc by unfold MemcpyPC; rw [entry]; decide +kernel) push
  have stop := memcpy_step_sp image (show MemcpyPC c.integer.pc by unfold MemcpyPC; rw [pop]; decide +kernel) restore
  have middle := memcpy_body_sp image body
  rw [entry] at start
  rw [pop] at stop
  rw [stop, middle, start]
  change a.integer.reg 2 + (-48#64) + 48 = a.integer.reg 2
  bv_omega

#print axioms memcpy_restore_sp

theorem fixedIntegerStep {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b : NoCompiler.ISA.RV64.Mixed.State}
    {atPc : Word} {raw : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32} {i : Instr}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : a.integer.pc = atPc)
    (fetch : fetchG Person.Program.Original.getL 0x8341c atPc = some raw)
    (zones : ¬ Person.ConvHot.Dc.mem atPc ∧ ¬ Person.ConvHot.Dq.mem atPc)
    (decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some (.integer i))
    (step : NoCompiler.ISA.RV64.Mixed.Step img P a b) :
    NoCompiler.ISA.RV64.Mixed.execInteger raw.1 i a.integer = some b.integer := by
  have left : Person.Program.Original.imgL.fetch atPc = some raw := by rw [Person.Program.Original.fetchL, fetch]
  have imageFetched : img.fetch a.integer.pc = some raw := by
    rw [pc]
    rcases image with rfl | rfl
    · exact left
    · exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans left
  cases step with
  | @exec code instr read decoder _ _ effect =>
    have rawEq := Option.some.inj (read.symm.trans imageFetched)
    subst code
    have opEq := Option.some.inj (decoder.symm.trans decoded)
    subst instr
    simp only [NoCompiler.ISA.RV64.Mixed.exec, Option.map_eq_some_iff] at effect
    obtain ⟨u, code, eq⟩ := effect
    have same := congrArg NoCompiler.ISA.RV64.Mixed.State.integer eq
    exact same ▸ code

/-- At the byte-tail loop's store, the machine computes its destination from
the affine source cursor. Base, length, alignment and byte values are
arbitrary. The same loop is used for both short copies and word-copy tails. -/
theorem memcpy_tail_store_cursor {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b c d : NoCompiler.ISA.RV64.Mixed.State}
    {dst src : Word} {i : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (enter : a.integer.pc = 0xc9a90)
    (cursor : a.integer.reg 15 = src + BitVec.ofNat 64 i)
    (delta : a.integer.reg 14 = dst - src - 1)
    (loadByte : NoCompiler.ISA.RV64.Mixed.Step img P a b)
    (advance : NoCompiler.ISA.RV64.Mixed.Step img P b c)
    (address : NoCompiler.ISA.RV64.Mixed.Step img P c d) :
    d.integer.pc = 0xc9a9a ∧ d.integer.reg 13 = dst + BitVec.ofNat 64 i ∧
      d.integer.reg 15 = src + BitVec.ofNat 64 i + 1 ∧
      d.integer.reg 14 = a.integer.reg 14 ∧ d.integer.reg 11 = a.integer.reg 11 := by
  have load := fixedIntegerStep (raw := (.ordinary, 0x0007c603)) (i := .load .lbu 12 15 0)
    image enter (by decide +kernel) (by decide) (by decide) loadByte
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec] at load
  split at load
  · injection load with next
    have bpc : b.integer.pc = 0xc9a94 := by
      rw [← next]
      change a.integer.pc + 4 = 0xc9a94
      rw [enter]
      rfl
    have inc := fixedIntegerStep (raw := (.compressed, 0x00000785)) (i := .iop .addi 15 15 1)
      image bpc (by decide +kernel) (by decide) (by decide) advance
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, Option.map_some, Option.some.injEq] at inc
    have cpc : c.integer.pc = 0xc9a96 := by
      rw [← inc]
      change b.integer.pc + 2 = 0xc9a96
      rw [bpc]
      rfl
    have addr := fixedIntegerStep (raw := (.ordinary, 0x00f706b3)) (i := .rop .add 13 14 15)
      image cpc (by decide +kernel) (by decide) (by decide) address
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, Option.map_some, Option.some.injEq] at addr
    have nextPc : d.integer.pc = 0xc9a9a := by
      rw [← addr]
      change c.integer.pc + 4 = 0xc9a9a
      rw [cpc]
      rfl
    have c15 : c.integer.reg 15 = a.integer.reg 15 + 1 := by
      rw [← inc]
      simp only [State.setPc_reg, State.reg_setReg_same _ 15 _ (by decide)]
      change b.integer.reg 15 + 1 = a.integer.reg 15 + 1
      rw [← next]
      simp only [State.setPc_reg, State.reg_setReg_other _ 12 _ 15 (by decide)]
    have c14 : c.integer.reg 14 = a.integer.reg 14 := by
      rw [← inc, ← next]
      simp only [State.setPc_reg, State.reg_setReg_other _ 15 _ 14 (by decide),
        State.reg_setReg_other _ 12 _ 14 (by decide)]
    have c11 : c.integer.reg 11 = a.integer.reg 11 := by
      rw [← inc, ← next]
      simp only [State.setPc_reg, State.reg_setReg_other _ 15 _ 11 (by decide),
        State.reg_setReg_other _ 12 _ 11 (by decide)]
    refine ⟨nextPc, ?_, ?_, ?_, ?_⟩
    · rw [← addr]
      simp only [State.setPc_reg, State.reg_setReg_same _ 13 _ (by decide)]
      change c.integer.reg 14 + c.integer.reg 15 = dst + BitVec.ofNat 64 i
      rw [c14, c15, cursor, delta]
      bv_omega
    · rw [← addr]
      simp only [State.setPc_reg, State.reg_setReg_other _ 13 _ 15 (by decide), c15, cursor]
    · rw [← addr]
      simp only [State.setPc_reg, State.reg_setReg_other _ 13 _ 14 (by decide), c14]
    · rw [← addr]
      simp only [State.setPc_reg, State.reg_setReg_other _ 13 _ 11 (by decide), c11]
  · contradiction

structure MemcpyTailAt (dst src : Word) (length cursor : Nat) (s : State) : Prop where
  pc : s.pc = 0xc9a90
  current : s.reg 15 = src + BitVec.ofNat 64 cursor
  limit : s.reg 11 = src + BitVec.ofNat 64 length
  bias : s.reg 14 = dst - src - 1
  inside : cursor < length

/-- Each actual byte-tail iteration writes within its destination span and
either advances the same invariant or reaches the memcpy epilogue. -/
theorem memcpy_tail_iteration {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {a b c d e f : NoCompiler.ISA.RV64.Mixed.State} {dst src : Word} {i n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (range : n < 2 ^ 64) (loop : MemcpyTailAt dst src n i a.integer)
    (loadByte : NoCompiler.ISA.RV64.Mixed.Step img P a b) (advance : NoCompiler.ISA.RV64.Mixed.Step img P b c)
    (address : NoCompiler.ISA.RV64.Mixed.Step img P c d) (storeByte : NoCompiler.ISA.RV64.Mixed.Step img P d e)
    (branch : NoCompiler.ISA.RV64.Mixed.Step img P e f) :
    MemcpyWriteWithin (fun x => (x - dst).toNat < n) d.integer ∧
    ((f.integer.pc = 0xc9aa2 ∧ i + 1 = n) ∨ MemcpyTailAt dst src n (i + 1) f.integer) := by
  obtain ⟨dpc, dest, current, bias, limit⟩ :=
    memcpy_tail_store_cursor image loop.pc loop.current loop.bias loadByte advance address
  have expr := fixedIntegerStep (raw := (.ordinary, 0x00c68023)) (i := .store .sb 13 12 0)
    image dpc (by decide +kernel) (by decide) (by decide) storeByte
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec] at expr
  split at expr
  · injection expr with stored
    have epc : e.integer.pc = 0xc9a9e := by
      rw [← stored]
      change d.integer.pc + 4 = 0xc9a9e
      rw [dpc]
      rfl
    have next := fixedIntegerStep (raw := (.ordinary, 0xfef599e3)) (i := .branch .bne 11 15 (-14))
      image epc (by decide +kernel) (by decide) (by decide) branch
    have notches : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := loop.inside; omega)]
    have boundWord : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt range]
    have progressed : e.integer.reg 15 = src + BitVec.ofNat 64 (i + 1) := by
      rw [← stored]
      simp only [State.setMem_reg, State.setPc_reg, current, BitVec.ofNat_add]
      bv_omega
    have stopAt : e.integer.reg 11 = src + BitVec.ofNat 64 n := by
      rw [← stored]
      simp only [State.setMem_reg, State.setPc_reg, limit, loop.limit]
    refine ⟨?_, ?_⟩
    · intro base off size chosen k hk
      rw [dpc] at chosen
      have row : memcpyStores.lookup 0xc9a9a = some (13, 0, 1) := by decide +kernel
      rw [row] at chosen
      cases chosen
      have zero : k = 0 := by omega
      subst k
      have idx : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := loop.inside; omega)]
      have addr : ea d.integer 13 0 + BitVec.ofNat 64 0 = dst + BitVec.ofNat 64 i := by
        change d.integer.reg 13 + (0 : Word) + (0 : Word) = dst + BitVec.ofNat 64 i
        rw [dest]
        bv_omega
      rw [addr]
      have lt := loop.inside
      bv_omega
    · by_cases done : i + 1 = n
      · left
        have equal : e.integer.reg 11 = e.integer.reg 15 := by rw [stopAt, progressed, done]
        simp only [NoCompiler.ISA.RV64.Mixed.execInteger, evalBr, equal, bne_self_eq_false, Bool.false_eq_true,
          ite_false, Option.some.injEq] at next
        constructor
        · rw [← next]
          change e.integer.pc + 4 = 0xc9aa2
          rw [epc]
          rfl
        · exact done
      · right
        have notEqual : e.integer.reg 11 ≠ e.integer.reg 15 := by
          rw [stopAt, progressed]
          intro eq
          apply done
          have canceled : BitVec.ofNat 64 n = BitVec.ofNat 64 (i + 1) := by bv_omega
          have same := congrArg BitVec.toNat canceled
          omega
        simp only [NoCompiler.ISA.RV64.Mixed.execInteger, evalBr, bne_iff_ne.mpr notEqual, ite_true] at next
        have go : aligned (e.integer.pc + (-14 : BitVec 13).signExtend 64) 2 := by
          rw [epc]
          decide
        rw [ite_eq_left go] at next
        injection next with reached
        refine ⟨?_, ?_, ?_, ?_, by have := loop.inside; omega⟩
        · rw [← reached]
          change e.integer.pc + (-14 : BitVec 13).signExtend 64 = 0xc9a90
          rw [epc]
          rfl
        · rw [← reached, State.setPc_reg, progressed]
        · rw [← reached, State.setPc_reg, stopAt]
        · rw [← reached, State.setPc_reg, ← stored]
          simp only [State.setPc_reg, State.setMem_reg, bias, loop.bias]
  · contradiction

private theorem fixedMemcpySucc {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b : NoCompiler.ISA.RV64.Mixed.State}
    {pc : Word} {L : List Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (point : a.integer.pc = pc)
    (check : ((fetchG Person.Program.Original.getL 0x8341c pc).bind fun raw =>
      (NoCompiler.ISA.RV64.Mixed.decodeFetched raw).bind fun op => staticSuccs pc raw.1 op) = some L)
    (zones : ¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc)
    (step : NoCompiler.ISA.RV64.Mixed.Step img P a b) : b.integer.pc ∈ L := by
  obtain ⟨raw, fetch, decode⟩ := Option.bind_eq_some_iff.mp check
  obtain ⟨op, decoded, next⟩ := Option.bind_eq_some_iff.mp decode
  have left : Person.Program.Original.imgL.fetch pc = some raw := by rw [Person.Program.Original.fetchL, fetch]
  have fetched : img.fetch a.integer.pc = some raw := by
    rw [point]
    rcases image with rfl | rfl
    · exact left
    · exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans left
  exact step_succ step fetched decoded (by rwa [point])

def MemcpyTailPC (s : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  s.integer.pc ∈ [0xc9a90, 0xc9a94, 0xc9a96, 0xc9a9a, 0xc9a9e]

private theorem runStep {σ : Type} {step : σ → σ → Prop} {inside : σ → Prop}
    {a b : σ} {k : Nat} (run : Core.Run.N step inside k a b) (live : inside a) :
    ∃ c j, k = j + 1 ∧ step a c ∧ Core.Run.N step inside j c b := by
  cases run with
  | done dead => exact False.elim (dead live)
  | @step n _ c _ _ one rest => exact ⟨c, n, rfl, one, rest⟩

private theorem noMemcpyStore {s : State} {pc : Word} {writes : Word → Prop}
    (atPc : s.pc = pc) (none : memcpyStores.lookup pc = none) : MemcpyWriteWithin writes s := by
  intro r off n found
  rw [atPc, none] at found
  cases found

theorem memcpy_tail_run {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b : NoCompiler.ISA.RV64.Mixed.State}
    {dst src : Word} {i n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (range : n < 2 ^ 64) (start : MemcpyTailAt dst src n i a.integer)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyTailPC a b) :
    b.integer.pc = 0xc9aa2 ∧ Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img P)
      (fun s => MemcpyPC s.integer.pc ∧ MemcpyWriteWithin (fun x => (x - dst).toNat < n) s.integer)
      a b := by
  obtain ⟨steps, counted⟩ := Core.Run.toN run
  clear run
  induction steps using Nat.strongRecOn generalizing a i with
  | ind steps ih =>
    obtain ⟨p, k1, l1, read, r1⟩ := runStep counted
      (show MemcpyTailPC a by unfold MemcpyTailPC; rw [start.pc]; decide)
    have ppc : p.integer.pc = 0xc9a94 := by
      have next := fixedMemcpySucc (L := [0xc9a94]) image start.pc
        (by decide +kernel) (by decide) read
      exact List.mem_singleton.mp next
    obtain ⟨q, k2, l2, incr, r2⟩ := runStep r1 (show MemcpyTailPC p by unfold MemcpyTailPC; rw [ppc]; decide)
    have qpc : q.integer.pc = 0xc9a96 := by
      have next := fixedMemcpySucc (L := [0xc9a96]) image ppc (by decide +kernel) (by decide) incr
      exact List.mem_singleton.mp next
    obtain ⟨r, k3, l3, addr, r3⟩ := runStep r2 (show MemcpyTailPC q by unfold MemcpyTailPC; rw [qpc]; decide)
    have rpc : r.integer.pc = 0xc9a9a := by
      have next := fixedMemcpySucc (L := [0xc9a9a]) image qpc (by decide +kernel) (by decide) addr
      exact List.mem_singleton.mp next
    obtain ⟨t, k4, l4, write, r4⟩ := runStep r3 (show MemcpyTailPC r by unfold MemcpyTailPC; rw [rpc]; decide)
    have tpc : t.integer.pc = 0xc9a9e := by
      have next := fixedMemcpySucc (L := [0xc9a9e]) image rpc (by decide +kernel) (by decide) write
      exact List.mem_singleton.mp next
    obtain ⟨u, k5, l5, jump, remain⟩ := runStep r4 (show MemcpyTailPC t by unfold MemcpyTailPC; rw [tpc]; decide)
    obtain ⟨within, outcome⟩ := memcpy_tail_iteration image range start read incr addr write jump
    have tail : b.integer.pc = 0xc9aa2 ∧
        Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img P)
          (fun s => MemcpyPC s.integer.pc ∧ MemcpyWriteWithin (fun x => (x - dst).toNat < n) s.integer)
          u b := by
      rcases outcome with ⟨finish, _⟩ | cont
      · have eq := remain.final (show ¬ MemcpyTailPC u by unfold MemcpyTailPC; rw [finish]; decide)
        subst b
        exact ⟨finish, .refl _⟩
      · exact ih k5 (by omega) cont remain
    have site {s : NoCompiler.ISA.RV64.Mixed.State} {pc : Word} (eq : s.integer.pc = pc)
        (inside : MemcpyPC pc) (none : memcpyStores.lookup pc = none) :
        MemcpyPC s.integer.pc ∧ MemcpyWriteWithin (fun x => (x - dst).toNat < n) s.integer :=
      ⟨eq.symm ▸ inside, noMemcpyStore eq none⟩
    refine ⟨tail.1, .step (site start.pc (by unfold MemcpyPC; decide +kernel) (by decide +kernel))
      read (.step (site ppc (by unfold MemcpyPC; decide +kernel) (by decide +kernel))
      incr (.step (site qpc (by unfold MemcpyPC; decide +kernel) (by decide +kernel))
      addr (.step ⟨by unfold MemcpyPC; rw [rpc]; decide +kernel, within⟩ write
        (.step (site tpc (by unfold MemcpyPC; decide +kernel) (by decide +kernel)) jump tail.2))))⟩

#print axioms memcpy_tail_run

/-- The copy selects a byte tail from a destination, source and remaining
length. This sequence is shared by the short and word-copy branches. -/
theorem memcpy_tail_setup {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b c d e f : NoCompiler.ISA.RV64.Mixed.State}
    {dst src count : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : a.integer.pc = 0xc9a84)
    (dstReg : a.integer.reg 14 = dst) (srcReg : a.integer.reg 8 = src)
    (countReg : a.integer.reg 12 = count)
    (adjust : NoCompiler.ISA.RV64.Mixed.Step img P a b) (copy : NoCompiler.ISA.RV64.Mixed.Step img P b c)
    (limit : NoCompiler.ISA.RV64.Mixed.Step img P c d) (bias : NoCompiler.ISA.RV64.Mixed.Step img P d e)
    (branch : NoCompiler.ISA.RV64.Mixed.Step img P e f) :
    (count = 0 ∧ f.integer.pc = 0xc9aa2) ∨ MemcpyTailAt dst src count.toNat 0 f.integer := by
  have adj := fixedIntegerStep (raw := (.compressed, 0x0000177d)) (i := .iop .addi 14 14 (-1))
    image pc (by decide +kernel) (by decide) (by decide) adjust
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, Option.map_some, Option.some.injEq] at adj
  have bpc : b.integer.pc = 0xc9a86 := by rw [← adj]; exact congrArg (· + 2) pc
  have copySrc := fixedIntegerStep (raw := (.compressed, 0x000087a2)) (i := .rop .add 15 0 8)
    image bpc (by decide +kernel) (by decide) (by decide) copy
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, Option.map_some, Option.some.injEq] at copySrc
  have cpc : c.integer.pc = 0xc9a88 := by rw [← copySrc]; exact congrArg (· + 2) bpc
  have lim := fixedIntegerStep (raw := (.ordinary, 0x008605b3)) (i := .rop .add 11 12 8)
    image cpc (by decide +kernel) (by decide) (by decide) limit
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, Option.map_some, Option.some.injEq] at lim
  have dpc : d.integer.pc = 0xc9a8c := by rw [← lim]; exact congrArg (· + 4) cpc
  have sub := fixedIntegerStep (raw := (.compressed, 0x00008f01)) (i := .rop .sub 14 14 8)
    image dpc (by decide +kernel) (by decide) (by decide) bias
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, Option.map_some, Option.some.injEq] at sub
  have epc : e.integer.pc = 0xc9a8e := by rw [← sub]; exact congrArg (· + 2) dpc
  have next := fixedIntegerStep (raw := (.compressed, 0x0000ca11)) (i := .branch .beq 12 0 20)
    image epc (by decide +kernel) (by decide) (by decide) branch
  have eCount : e.integer.reg 12 = count := by
    rw [← sub, ← lim, ← copySrc, ← adj]
    simp only [State.setPc_reg, State.reg_setReg_other _ 14 _ 12 (by decide),
      State.reg_setReg_other _ 11 _ 12 (by decide), State.reg_setReg_other _ 15 _ 12 (by decide), countReg]
  have eSource : e.integer.reg 15 = src := by
    rw [← sub, ← lim, ← copySrc, ← adj]
    simp only [State.setPc_reg, State.reg_setReg_other _ 14 _ 15 (by decide),
      State.reg_setReg_other _ 11 _ 15 (by decide), State.reg_setReg_same _ 15 _ (by decide),
      State.reg_setReg_other _ 14 _ 8 (by decide),
      State.reg_zero, srcReg]
    change (0 : Word) + src = src
    bv_omega
  have eLimit : e.integer.reg 11 = src + count := by
    rw [← sub, ← lim, ← copySrc, ← adj]
    simp only [State.setPc_reg, State.reg_setReg_other _ 14 _ 11 (by decide),
      State.reg_setReg_same _ 11 _ (by decide), State.reg_setReg_other _ 15 _ 12 (by decide),
      State.reg_setReg_other _ 15 _ 8 (by decide), State.reg_setReg_other _ 14 _ 12 (by decide),
      State.reg_setReg_other _ 14 _ 8 (by decide), countReg, srcReg]
    change count + src = src + count
    bv_omega
  have eBias : e.integer.reg 14 = dst - src - 1 := by
    rw [← sub, ← lim, ← copySrc, ← adj]
    simp only [State.setPc_reg, State.reg_setReg_same _ 14 _ (by decide),
      State.reg_setReg_other _ 11 _ 14 (by decide), State.reg_setReg_other _ 15 _ 14 (by decide),
      State.reg_setReg_other _ 11 _ 8 (by decide), State.reg_setReg_other _ 15 _ 8 (by decide),
      State.reg_setReg_other _ 14 _ 8 (by decide), dstReg, srcReg]
    change dst + (-1#64) - src = dst - src - 1
    bv_omega
  by_cases empty : count = 0
  · left
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, evalBr, eCount, empty, State.reg_zero, beq_self_eq_true, ite_true] at next
    rw [epc] at next
    change some (e.integer.setPc 0xc9aa2) = some f.integer at next
    injection next with atExit
    exact ⟨empty, by rw [← atExit]; rfl⟩
  · right
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, evalBr, eCount, State.reg_zero, beq_eq_false_iff_ne.mpr empty,
      Bool.false_eq_true, ite_false, Option.some.injEq] at next
    rw [← next]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change e.integer.pc + 2 = 0xc9a90
      rw [epc]
      rfl
    · simp only [State.setPc_reg, eSource]
      bv_omega
    · rw [State.setPc_reg, eLimit, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [State.setPc_reg, eBias]
    · bv_omega

#print axioms memcpy_tail_setup

structure MemcpyPeelAt (dst : Word) (count cursor : Nat) (s : State) : Prop where
  pc : s.pc = 0xc9a52
  current : s.reg 14 = dst + BitVec.ofNat 64 cursor
  limit : s.reg 19 = dst + BitVec.ofNat 64 count
  inside : cursor < count

/-- The alignment peel writes one byte of the initial destination prefix.
This statement is independent of the source bytes and destination alignment. -/
theorem memcpy_peel_iteration {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {a b c d e f : NoCompiler.ISA.RV64.Mixed.State} {dst : Word} {i n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (range : n < 2 ^ 64) (loop : MemcpyPeelAt dst n i a.integer)
    (loadByte : NoCompiler.ISA.RV64.Mixed.Step img P a b) (advanceDst : NoCompiler.ISA.RV64.Mixed.Step img P b c)
    (advanceSrc : NoCompiler.ISA.RV64.Mixed.Step img P c d) (storeByte : NoCompiler.ISA.RV64.Mixed.Step img P d e)
    (branch : NoCompiler.ISA.RV64.Mixed.Step img P e f) :
    MemcpyWriteWithin (fun x => (x - dst).toNat < n) d.integer ∧
    ((f.integer.pc = 0xc9a62 ∧ i + 1 = n) ∨ MemcpyPeelAt dst n (i + 1) f.integer) := by
  have load := fixedIntegerStep (raw := (.ordinary, 0x0007c683)) (i := .load .lbu 13 15 0)
    image loop.pc (by decide +kernel) (by decide) (by decide) loadByte
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec] at load
  split at load
  · injection load with loaded
    have bpc : b.integer.pc = 0xc9a56 := by rw [← loaded]; exact congrArg (· + 4) loop.pc
    have incDst := fixedIntegerStep (raw := (.compressed, 0x00000705)) (i := .iop .addi 14 14 1)
      image bpc (by decide +kernel) (by decide) (by decide) advanceDst
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, Option.map_some, Option.some.injEq] at incDst
    have cpc : c.integer.pc = 0xc9a58 := by rw [← incDst]; exact congrArg (· + 2) bpc
    have incSrc := fixedIntegerStep (raw := (.compressed, 0x00000785)) (i := .iop .addi 15 15 1)
      image cpc (by decide +kernel) (by decide) (by decide) advanceSrc
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, Option.map_some, Option.some.injEq] at incSrc
    have dpc : d.integer.pc = 0xc9a5a := by rw [← incSrc]; exact congrArg (· + 2) cpc
    have cur : d.integer.reg 14 = dst + BitVec.ofNat 64 (i + 1) := by
      rw [← incSrc, ← incDst, ← loaded]
      simp only [State.setPc_reg, State.reg_setReg_other _ 15 _ 14 (by decide),
        State.reg_setReg_same _ 14 _ (by decide), State.reg_setReg_other _ 13 _ 14 (by decide), loop.current]
      change dst + BitVec.ofNat 64 i + 1 = dst + BitVec.ofNat 64 (i + 1)
      rw [BitVec.ofNat_add]
      bv_omega
    have endPtr : d.integer.reg 19 = dst + BitVec.ofNat 64 n := by
      rw [← incSrc, ← incDst, ← loaded]
      simp only [State.setPc_reg, State.reg_setReg_other _ 15 _ 19 (by decide),
        State.reg_setReg_other _ 14 _ 19 (by decide), State.reg_setReg_other _ 13 _ 19 (by decide), loop.limit]
    have expr := fixedIntegerStep (raw := (.ordinary, 0xfed70fa3)) (i := .store .sb 14 13 (-1))
      image dpc (by decide +kernel) (by decide) (by decide) storeByte
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec] at expr
    split at expr
    · injection expr with stored
      have epc : e.integer.pc = 0xc9a5e := by rw [← stored]; exact congrArg (· + 4) dpc
      have next := fixedIntegerStep (raw := (.ordinary, 0xfee99ae3)) (i := .branch .bne 19 14 (-12))
        image epc (by decide +kernel) (by decide) (by decide) branch
      have cur' : e.integer.reg 14 = dst + BitVec.ofNat 64 (i + 1) := by
        rw [← stored]
        simp only [State.setPc_reg, State.setMem_reg, cur]
      have limit' : e.integer.reg 19 = dst + BitVec.ofNat 64 n := by
        rw [← stored]
        simp only [State.setPc_reg, State.setMem_reg, endPtr]
      refine ⟨?_, ?_⟩
      · intro base off size chosen k hk
        rw [dpc] at chosen
        have row : memcpyStores.lookup 0xc9a5a = some (14, -1, 1) := by decide +kernel
        rw [row] at chosen
        cases chosen
        have k0 : k = 0 := by omega
        subst k
        have idx : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := loop.inside; omega)]
        have addr : ea d.integer 14 (-1) + BitVec.ofNat 64 0 = dst + BitVec.ofNat 64 i := by
          change d.integer.reg 14 + (-1#64) + (0 : Word) = dst + BitVec.ofNat 64 i
          rw [cur, BitVec.ofNat_add]
          bv_omega
        rw [addr]
        have h := loop.inside
        bv_omega
      · by_cases done : i + 1 = n
        · left
          have same : e.integer.reg 19 = e.integer.reg 14 := by rw [limit', cur', done]
          simp only [NoCompiler.ISA.RV64.Mixed.execInteger, evalBr, same, bne_self_eq_false, Bool.false_eq_true,
            ite_false, Option.some.injEq] at next
          rw [← next]
          exact ⟨congrArg (· + 4) epc, done⟩
        · right
          have different : e.integer.reg 19 ≠ e.integer.reg 14 := by
            rw [limit', cur']
            intro eq
            apply done
            have stepLt : i + 1 < 2 ^ 64 := by have := loop.inside; omega
            have canceled : BitVec.ofNat 64 n = BitVec.ofNat 64 (i + 1) := by bv_omega
            have same := congrArg BitVec.toNat canceled
            simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt range, Nat.mod_eq_of_lt stepLt] using same.symm
          simp only [NoCompiler.ISA.RV64.Mixed.execInteger, evalBr, bne_iff_ne.mpr different, ite_true] at next
          have go : aligned (e.integer.pc + (-12 : BitVec 13).signExtend 64) 2 := by rw [epc]; decide
          rw [ite_eq_left go] at next
          injection next with reached
          refine ⟨?_, ?_, ?_, by have := loop.inside; omega⟩
          · rw [← reached]
            change e.integer.pc + (-12 : BitVec 13).signExtend 64 = 0xc9a52
            rw [epc]
            rfl
          · rw [← reached, State.setPc_reg, cur']
          · rw [← reached, State.setPc_reg, limit']
    · cases expr
  · cases load

def MemcpyPeelPC (s : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  s.integer.pc ∈ [0xc9a52, 0xc9a56, 0xc9a58, 0xc9a5a, 0xc9a5e]

theorem memcpy_peel_run {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b : NoCompiler.ISA.RV64.Mixed.State}
    {dst : Word} {i n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (range : n < 2 ^ 64) (start : MemcpyPeelAt dst n i a.integer)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyPeelPC a b) :
    b.integer.pc = 0xc9a62 ∧ Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img P)
      (fun s => MemcpyPC s.integer.pc ∧ MemcpyWriteWithin (fun x => (x - dst).toNat < n) s.integer)
      a b := by
  obtain ⟨steps, counted⟩ := Core.Run.toN run
  clear run
  induction steps using Nat.strongRecOn generalizing a i with
  | ind steps ih =>
    obtain ⟨p, k1, l1, read, r1⟩ := runStep counted
      (show MemcpyPeelPC a by unfold MemcpyPeelPC; rw [start.pc]; decide)
    have ppc : p.integer.pc = 0xc9a56 := by
      have next := fixedMemcpySucc (L := [0xc9a56]) image start.pc
        (by decide +kernel) (by decide) read
      exact List.mem_singleton.mp next
    obtain ⟨q, k2, l2, incr, r2⟩ := runStep r1 (show MemcpyPeelPC p by unfold MemcpyPeelPC; rw [ppc]; decide)
    have qpc : q.integer.pc = 0xc9a58 := by
      have next := fixedMemcpySucc (L := [0xc9a58]) image ppc (by decide +kernel) (by decide) incr
      exact List.mem_singleton.mp next
    obtain ⟨r, k3, l3, addr, r3⟩ := runStep r2 (show MemcpyPeelPC q by unfold MemcpyPeelPC; rw [qpc]; decide)
    have rpc : r.integer.pc = 0xc9a5a := by
      have next := fixedMemcpySucc (L := [0xc9a5a]) image qpc (by decide +kernel) (by decide) addr
      exact List.mem_singleton.mp next
    obtain ⟨t, k4, l4, write, r4⟩ := runStep r3 (show MemcpyPeelPC r by unfold MemcpyPeelPC; rw [rpc]; decide)
    have tpc : t.integer.pc = 0xc9a5e := by
      have next := fixedMemcpySucc (L := [0xc9a5e]) image rpc (by decide +kernel) (by decide) write
      exact List.mem_singleton.mp next
    obtain ⟨u, k5, l5, jump, remain⟩ := runStep r4 (show MemcpyPeelPC t by unfold MemcpyPeelPC; rw [tpc]; decide)
    obtain ⟨within, outcome⟩ := memcpy_peel_iteration image range start read incr addr write jump
    have tail : b.integer.pc = 0xc9a62 ∧
        Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img P)
          (fun s => MemcpyPC s.integer.pc ∧ MemcpyWriteWithin (fun x => (x - dst).toNat < n) s.integer)
          u b := by
      rcases outcome with ⟨finish, _⟩ | cont
      · have eq := remain.final (show ¬ MemcpyPeelPC u by unfold MemcpyPeelPC; rw [finish]; decide)
        subst b
        exact ⟨finish, .refl _⟩
      · exact ih k5 (by omega) cont remain
    have site {s : NoCompiler.ISA.RV64.Mixed.State} {pc : Word} (eq : s.integer.pc = pc)
        (inside : MemcpyPC pc) (none : memcpyStores.lookup pc = none) :
        MemcpyPC s.integer.pc ∧ MemcpyWriteWithin (fun x => (x - dst).toNat < n) s.integer :=
      ⟨eq.symm ▸ inside, noMemcpyStore eq none⟩
    refine ⟨tail.1, .step (site start.pc (by unfold MemcpyPC; decide +kernel) (by decide +kernel))
      read (.step (site ppc (by unfold MemcpyPC; decide +kernel) (by decide +kernel))
      incr (.step (site qpc (by unfold MemcpyPC; decide +kernel) (by decide +kernel))
      addr (.step ⟨by unfold MemcpyPC; rw [rpc]; decide +kernel, within⟩ write
        (.step (site tpc (by unfold MemcpyPC; decide +kernel) (by decide +kernel)) jump tail.2))))⟩

/-- All iterations of the actual short-copy or aligned-copy byte tail have
a Linux memory frame. The initial tail cursor is the cutpoint invariant. -/
theorem memcpy_tail_process_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {dst src : Word} {i n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (range : n < 2 ^ 64) (start : MemcpyTailAt dst src n i s.cpu.integer)
    (path : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => MemcpyTailPC c.cpu) s t) :
    t.cpu.integer.pc = 0xc9aa2 ∧
      ∀ x, n ≤ (x - dst).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x := by
  have supported (a : NoCompiler.ISA.RV64.Mixed.State) (inside : MemcpyTailPC a) : MemcpyPC a.integer.pc := by
    have checked : [0xc9a90#64, 0xc9a94, 0xc9a96, 0xc9a9a, 0xc9a9e].all
        (fun pc => memcpyPCs.contains pc) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp checked _ inside)
  have tail := memcpy_tail_run image range start (memcpy_process_run image supported path)
  exact ⟨tail.1, fun x hn => memcpy_hardware_frame image tail.2 x (Nat.not_lt.mpr hn)⟩

theorem memcpy_peel_process_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {dst : Word} {i n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (range : n < 2 ^ 64) (start : MemcpyPeelAt dst n i s.cpu.integer)
    (path : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => MemcpyPeelPC c.cpu) s t) :
    t.cpu.integer.pc = 0xc9a62 ∧
      ∀ x, n ≤ (x - dst).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x := by
  have supported (a : NoCompiler.ISA.RV64.Mixed.State) (inside : MemcpyPeelPC a) : MemcpyPC a.integer.pc := by
    have checked : [0xc9a52#64, 0xc9a56, 0xc9a58, 0xc9a5a, 0xc9a5e].all
        (fun pc => memcpyPCs.contains pc) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp checked _ inside)
  have peel := memcpy_peel_run image range start (memcpy_process_run image supported path)
  exact ⟨peel.1, fun x hn => memcpy_hardware_frame image peel.2 x (Nat.not_lt.mpr hn)⟩

#print axioms memcpy_tail_process_frame
#print axioms memcpy_peel_process_frame
#print axioms memcpy_peel_run
#print axioms memcpy_peel_iteration
#print axioms memcpy_tail_iteration
#print axioms memcpy_tail_store_cursor
#print axioms memcpy_step_sp
#print axioms memcpy_frame
#print axioms memcpyStoreOperands

end Person.Program.Tensor.EvalFrame
