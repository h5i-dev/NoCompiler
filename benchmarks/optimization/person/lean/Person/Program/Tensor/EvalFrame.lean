import Person.Program.Tensor.EvalMemcpyFrame
open NoCompiler.ISA.RV64.Rel

/-! # ConvEval's prefix keeps its caller's save window

The prefix up to the conv call as permission-checked Linux runs (`process_prefix_frame`): the
quantized parameters, the shape copies through `memcpy` (`shape_memcpy_window`), the context
stub's jump and the word-copy dispatch target, over the read-only tables. -/

namespace Person.Program.Tensor.EvalFrame
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

open Person.Program.Caller.Provenance Person.Program.Caller.Plans

theorem prefixAtExit {c : Code} {D : Dom} {s t : State} {Post : State → Prop}
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf c) (inDom D) s t)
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

/-- The actual linked execution phases of ConvParamsQuantized, through the
restore block. Its last ret is an independently checked ordinary helper step. -/
def QuantizedPC (s : State) : Prop :=
  inDom QuantizedSetup.domain s ∨ s.pc = 0x8dde8 ∨ inDom RuntimePadding.domain s ∨
    s.pc = 0x90a2c ∨ inDom QuantizedRestore.domain s

private theorem splitProcessRun {σ : Type} {step : σ → σ → Prop} {D E : σ → Prop}
    {s t : σ} (sub : ∀ u, D u → E u) (run : Core.Run step E s t) :
    ∃ mid, Core.Run step D s mid ∧ Core.Run step E mid t := by
  induction run with
  | @done u outside => exact ⟨u, .done (fun active => outside (sub u active)), .done outside⟩
  | @step u v _ active one rest ih =>
    by_cases localPc : D u
    · obtain ⟨w, head, tail⟩ := ih
      exact ⟨w, .step localPc one head, tail⟩
    · exact ⟨u, .done localPc, .step active one rest⟩

private theorem processTake {σ : Type} {step : σ → σ → Prop} {D : σ → Prop} {s t : σ}
    (run : Core.Run step D s t) (inside : D s) : ∃ u, step s u ∧ Core.Run step D u t := by
  cases run with
  | done outside => contradiction
  | step _ one tail => exact ⟨_, one, tail⟩

theorem ordinary_process_effect {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {pc : Word} {raw : BitVec 32} {i : Instr} {endState : State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (here : s.cpu.integer.pc = pc)
    (fetch : Person.Program.Original.imgL.fetch pc = some (.ordinary, raw))
    (conv : ¬ Person.ConvHot.Dc.mem pc) (requant : ¬ Person.ConvHot.Dq.mem pc)
    (dec : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, raw) = some (.integer i))
    (safe : raw ≠ 0x00000073)
    (effect : NoCompiler.ISA.RV64.Mixed.execInteger .ordinary i s.cpu.integer = some endState)
    (edge : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    t.cpu.integer = endState := by
  have bound : img.fetch s.cpu.integer.pc = some (.ordinary, raw) := by
    rw [here]
    rcases image with rfl | rfl
    · exact fetch
    · exact (Person.ConvHot.hfetch _ conv requant).symm.trans fetch
  have regular : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [bound]
    exact fun bad => safe (Prod.mk.inj (Option.some.inj bad)).2
  have hw := (NoCompiler.Deployment.Linux.hardware_projection regular edge).1
  exact Option.some.inj ((NoCompiler.ISA.RV64.Rel.MixedBlock.execInteger_of_bound bound dec hw).symm.trans effect)

/-- Preserve ConvEval's caller frames using the actual Linux execution
of the quantized-parameter helper and its linked padding call. -/
theorem quantized_process_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8dd8c) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => QuantizedPC c.cpu.integer) s t) : QuantizedFrame s.cpu.integer t.cpu.integer := by
  have binding (c : Code) (bound : Person.Program.Caller.Provenance.bound c) : bindB img c = true := by
    rcases image with rfl | rfl
    · exact bound.1
    · exact bound.2
  obtain ⟨a, setup, tail⟩ := splitProcessRun
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => inDom QuantizedSetup.domain c.cpu.integer)
    (fun _ h => Or.inl h) run
  have start := contiguous_aligned_process_run (n := 23)
    (binding _ quantizedSetup_bound) (by decide) (by decide +kernel) setup (by rw [entry]; decide)
  have setupFacts := prefixAtExit start (quantized_setup entry live link) (fun u post => by
    intro inside
    exact (by decide : ¬ QuantizedSetup.domain.mem 0x8dde8) (post.pc ▸ inside.1))
  obtain ⟨b, enter, tail⟩ := processTake tail (Or.inr (Or.inl setupFacts.pc))
  have atPadding := ordinary_process_effect image setupFacts.pc
    (raw := 0xc30080e7) (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0xc30080e7) =
      some (.integer (.jalr 1 1 (-976))) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x8ddec).setPc 0x90a14)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, setupFacts.pc, setupFacts.link]; rfl) enter
  have bPc : b.cpu.integer.pc = 0x90a14 := congrArg State.pc atPadding
  have bRa : b.cpu.integer.reg 1 = 0x8ddec := by
    rw [atPadding, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  have bLive : b.cpu.integer.exit = none := by
    rw [atPadding, State.setPc_exit, State.setReg_exit, setupFacts.live]
  obtain ⟨c, padding, tail⟩ := splitProcessRun
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => inDom RuntimePadding.domain c.cpu.integer)
    (fun _ h => Or.inr (Or.inr (Or.inl h))) tail
  have paddingRun := contiguous_aligned_process_run (n := 6)
    (binding _ runtimePadding_bound) (by decide) (by decide +kernel) padding (by rw [bPc]; decide)
  have paddingFacts := prefixAtExit paddingRun
    (runtime_padding bPc bLive (by rw [bRa]; decide)) (fun u post => by
      intro inside
      exact (by decide : ¬ RuntimePadding.domain.mem 0x90a2c) (post.pc ▸ inside.1))
  obtain ⟨d, ret, tail⟩ := processTake tail (Or.inr (Or.inr (Or.inr (Or.inl paddingFacts.pc))))
  have cRa := paddingFacts.link.trans bRa
  have atRestore := ordinary_process_effect image paddingFacts.pc
    (raw := 0x00008067) (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00008067) =
      some (.integer (.jalr 0 1 0)) by decide) (by decide)
    (endState := c.cpu.integer.setPc 0x8ddec)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, cRa, NoCompiler.ISA.RV64.Lowering.setReg_zero]; rfl) ret
  have dPc : d.cpu.integer.pc = 0x8ddec := congrArg State.pc atRestore
  have dLive : d.cpu.integer.exit = none := by
    rw [atRestore, State.setPc_exit, paddingFacts.live]
  have dLink : aligned (d.cpu.integer.reg 1) 4 := by
    rw [atRestore, State.setPc_reg, cRa]
    decide
  obtain ⟨f, restore, tail⟩ := splitProcessRun
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => inDom QuantizedRestore.domain c.cpu.integer)
    (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h)))) tail
  have restoreRun := contiguous_aligned_process_run (n := 22)
    (binding _ quantizedRestore_bound) (by decide) (by decide +kernel) restore (by rw [dPc]; decide)
  have restored := prefixAtExit restoreRun (quantized_restore dPc dLive dLink) (fun u post => by
    intro inside
    exact (by decide : ¬ QuantizedRestore.domain.mem 0x8de44) (post.pc ▸ inside.1))
  have outside : ¬ QuantizedPC f.cpu.integer := by
    intro active
    rcases active with h | h | h | h | h
    · exact (by decide : ¬ QuantizedSetup.domain.mem 0x8de44)
        (Eq.mp (congrArg QuantizedSetup.domain.mem restored.pc) h.1)
    · exact (by decide : (0x8de44 : Word) ≠ 0x8dde8) (restored.pc.symm.trans h)
    · exact (by decide : ¬ RuntimePadding.domain.mem 0x8de44)
        (Eq.mp (congrArg RuntimePadding.domain.mem restored.pc) h.1)
    · exact (by decide : (0x8de44 : Word) ≠ 0x90a2c) (restored.pc.symm.trans h)
    · exact (by decide : ¬ QuantizedRestore.domain.mem 0x8de44)
        (Eq.mp (congrArg QuantizedRestore.domain.mem restored.pc) h.1)
  have done := (Core.Run.toN tail).choose_spec.final outside
  subst t
  have out : d.cpu.integer.reg 9 = s.cpu.integer.reg 10 := by
    rw [atRestore, State.setPc_reg, paddingFacts.out, atPadding, State.setPc_reg,
      State.reg_setReg_other _ 1 _ 9 (by decide), setupFacts.out]
  refine ⟨restored.pc, restored.live, ?_, ?_⟩
  · rw [restored.sp, atRestore, State.setPc_reg, paddingFacts.sp, atPadding,
      State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide), setupFacts.sp, BitVec.sub_add_cancel]
  · intro x stack record
    rw [restored.frame x (by rwa [out]), atRestore, State.setPc_mem, paddingFacts.mem,
      atPadding, State.setPc_mem, State.setReg_mem, setupFacts.frame x stack record]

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

#print axioms quantized_process_frame
#print axioms QuantizedFrame.keepsWindow

def memcpyWriteFootprint (s : State) (x : Word) : Prop :=
  (x - (s.reg 2 - 48)).toNat < 48 ∨ (x - s.reg 10).toNat < (s.reg 12).toNat

/-- The actual memcpy path preserves ConvEval's save window if the copied
payload fits in the caller's record below that window. -/
theorem shape_memcpy_window {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s : State} {entry done : NoCompiler.Deployment.Linux.Config OS} {offset : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : ShapeMemcpyEntry s entry.cpu.integer)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset)
    (length : offset + 4 + (entry.cpu.integer.reg 12).toNat ≤ 304)
    (path : Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => MemcpyPC c.cpu.integer.pc ∧
        MemcpyWriteWithin (memcpyWriteFootprint entry.cpu.integer) c.cpu.integer) entry done) :
    ∀ i < 16, done.cpu.integer.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
      s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) := by
  intro i hi
  let x := s.reg 2 + 304 + BitVec.ofNat 64 i
  have index : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  have off : (BitVec.ofNat 64 offset).toNat = offset := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64)]
  have untouched : ¬ memcpyWriteFootprint entry.cpu.integer x := by
    unfold memcpyWriteFootprint
    rw [prepared.sp, prepared.dst, output]
    unfold x
    intro footprint
    rcases footprint with scratch | record
    · bv_omega
    · bv_omega
  refine (memcpy_frame image path x untouched).trans (prepared.mem x ?_ ?_)
  · unfold x
    bv_omega
  · rw [output]
    unfold x
    bv_omega

#print axioms shape_memcpy_window

private noncomputable def fastFileL (i : Nat) : Option UInt8 :=
  if i < Person.Program.Original.origSize then getP 17 Person.Program.Original.origTree i else none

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
    Person.Program.Original.elfL.byte a = fastByte Person.Program.Original.elfL fastFileL a := by
  have file (i : Nat) : Person.Program.Original.elfL.bytes.data[i]? = fastFileL i :=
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
    (NoCompiler.readLE (fun a => (Person.Program.Original.elfL.byte a).getD 0) 0x60d98 8 = 0x89670) ∧
    (NoCompiler.readLE (fun a => (Person.Program.Original.elfL.byte a).getD 0) 0x60dc0 8 = 0x896e0) ∧
    (NoCompiler.readLE (fun a => (Person.ConvHot.elfP.byte a).getD 0) 0x60d98 8 = 0x89670) ∧
    (NoCompiler.readLE (fun a => (Person.ConvHot.elfP.byte a).getD 0) 0x60dc0 8 = 0x896e0) := by
  rw [show Person.Program.Original.elfL.byte = fastByte Person.Program.Original.elfL fastFileL from funext byteL,
    show Person.ConvHot.elfP.byte = fastByte Person.ConvHot.elfP fastFileP from funext byteP]
  decide +kernel

/-- The reachable linked-object invariant is carried through the verified
ordinary ConvEval prefix when the handle and object are outside the local
write footprint. -/
theorem process_prefix_context {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {ctx obj : Word} (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (path : Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => PrefixPC c.cpu.integer.pc ∨ HelperPC c.cpu.integer.pc) s t)
    (linked : MicroContextLinked s.cpu.integer ctx obj)
    (handleOutside : ∀ i < 8, 304 ≤ (ctx + BitVec.ofNat 64 i - s.cpu.integer.reg 2).toNat)
    (objectOutside : ∀ i < 8, 304 ≤ (obj + BitVec.ofNat 64 i - s.cpu.integer.reg 2).toNat) :
    MicroContextLinked t.cpu.integer ctx obj := by
  have frame := (process_prefix_footprint image path).2
  unfold MicroContextLinked MicroContextVptr at linked ⊢
  constructor
  · unfold read64 at *
    rw [Machine.readLE_congr (fun i hi => frame _ (handleOutside i hi))]
    exact linked.1
  · unfold read64 at *
    rw [Machine.readLE_congr (fun i hi => frame _ (objectOutside i hi))]
    exact linked.2

#print axioms process_prefix_context

def contextStubTarget (stub : ContextStub) : Word :=
  if stub.offset = 32 then 0x89670 else 0x896e0

private theorem context_member {stub : ContextStub} (site : stub ∈ contextStubs) :
    stub = ⟨0x88070, 32, 0x02063303⟩ ∨ stub = ⟨0x88080, 72, 0x04863303⟩ := by
  simpa only [contextStubs, List.mem_cons, List.not_mem_nil, or_false] using site

/-- The actual tail jump through the linked object's vtable resolves to the
corresponding read-only helper when the process retains the mapped slot. -/
theorem context_stub_jump {stub : ContextStub} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s : State} {a b : NoCompiler.ISA.RV64.Mixed.State} {obj : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (site : stub ∈ contextStubs) (prepared : ContextStubTarget stub s a.integer obj)
    (slotBytes : ∀ j < 8, s.mem (0x60d78 + stub.offset + BitVec.ofNat 64 j) =
       (Person.Program.Original.elfL.byte (0x60d78 + stub.offset + BitVec.ofNat 64 j)).getD 0)
    (step : NoCompiler.ISA.RV64.Mixed.Step img P a b) :
    b.integer.pc = contextStubTarget stub ∧ HelperPC b.integer.pc := by
  have copied : readLE s.mem (0x60d78 + stub.offset) 8 =
      readLE (fun a => (Person.Program.Original.elfL.byte a).getD 0) (0x60d78 + stub.offset) 8 :=
    Machine.readLE_congr slotBytes
  have target : a.integer.reg 6 = contextStubTarget stub := by
    rw [prepared.target]
    unfold read64
    rw [copied]
    rcases context_member site with rfl | rfl
    · exact congrArg (BitVec.ofNat 64) context_vtable_slots.1
    · exact congrArg (BitVec.ofNat 64) context_vtable_slots.2.1
  have fetch : fetchG Person.Program.Original.getL 0x8341c (stub.entry + 12) =
      some (.ordinary, 0x00030067) := by
    rcases context_member site with rfl | rfl <;> decide +kernel
  have zones : ¬ Person.ConvHot.Dc.mem (stub.entry + 12) ∧ ¬ Person.ConvHot.Dq.mem (stub.entry + 12) := by
    rcases context_member site with rfl | rfl <;> decide
  have execJump := fixedIntegerStep (raw := (.ordinary, 0x00030067)) (i := .jalr 0 6 0)
    image prepared.pc fetch zones (by decide) step
  have known : (contextStubTarget stub + (0 : Word)) &&& ~~~1 = contextStubTarget stub := by
    rcases context_member site with rfl | rfl <;> decide
  have alignedTarget : aligned (contextStubTarget stub) 2 := by
    rcases context_member site with rfl | rfl <;> decide
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger] at execJump
  rw [target] at execJump
  change (if aligned ((contextStubTarget stub + (0 : Word)) &&& ~~~1) 2
    then some ((a.integer.setReg 0 (a.integer.pc + 4)).setPc
      ((contextStubTarget stub + (0 : Word)) &&& ~~~1)) else none) =
    some b.integer at execJump
  rw [known, ite_eq_left alignedTarget] at execJump
  injection execJump with reached
  have pc : b.integer.pc = contextStubTarget stub := by rw [← reached]; rfl
  refine ⟨pc, ?_⟩
  rw [pc]
  rcases context_member site with rfl | rfl
  · exact ⟨(0x89670, 4), by decide, 0, by decide, rfl⟩
  · exact ⟨(0x896e0, 9), by decide, 0, by decide, rfl⟩

#print axioms context_stub_jump

/-- Both linked slots are in a read-only load mapping. The process still
needs a live MicroInterpreterContext object pointing to this address point. -/
theorem context_vtable_readOnly :
    (List.range 8).all (fun k =>
      [0x60d98#64, 0x60dc0#64].all (fun a =>
        [Person.Program.Original.elfL, Person.ConvHot.elfP].all (fun elf =>
          elf.readable (a + BitVec.ofNat 64 k) && !elf.writable (a + BitVec.ofNat 64 k)))) = true := by
  decide +kernel

def wordcopyTarget (mem : Mem) (i : Nat) : Word :=
  0x7d460 + loadVal .lw mem (0x7d460 + BitVec.ofNat 64 (4*i))

def wordcopyTargets : List Word :=
  [0xcaac0, 0xcaa68, 0xcaa74, 0xcaa86, 0xcaa94, 0xcaaa4, 0xcaab0, 0xca9fe]

/-- The aligned word-copy dispatch table resolves to eight checked starts.
Verification uses the load-mapped bytes of both final ELF files. -/
theorem wordcopy_elf_targets :
    (List.range 8).map (wordcopyTarget (fun a => (Person.Program.Original.elfL.byte a).getD 0)) =
      wordcopyTargets ∧
    (List.range 8).map (wordcopyTarget (fun a => (Person.ConvHot.elfP.byte a).getD 0)) =
      wordcopyTargets := by
  rw [show Person.Program.Original.elfL.byte = fastByte Person.Program.Original.elfL fastFileL from funext byteL,
    show Person.ConvHot.elfP.byte = fastByte Person.ConvHot.elfP fastFileP from funext byteP]
  decide +kernel

theorem wordcopy_table_readOnly :
    (List.range 32).all (fun k =>
      [Person.Program.Original.elfL, Person.ConvHot.elfP].all (fun elf =>
        elf.readable (0x7d460 + BitVec.ofNat 64 k) &&
          !elf.writable (0x7d460 + BitVec.ofNat 64 k))) = true := by
  decide +kernel

/-- Immutable runtime table bytes give a valid control target for any
dispatch index. No claim about source alignment or copied values is needed. -/
private theorem wordcopy_target_member {m : Mem} {i : Nat} (slot : i < 8)
    (bytes : ∀ j < 32, m (0x7d460 + BitVec.ofNat 64 j) =
       (Person.Program.Original.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0) :
    wordcopyTarget m i ∈ wordcopyTargets := by
  have same : wordcopyTarget m i =
      wordcopyTarget (fun a => (Person.Program.Original.elfL.byte a).getD 0) i := by
    unfold wordcopyTarget
    congr 1
    apply loadVal_congr
    apply Machine.readLE_congr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bytes (4 * i + j) (by change j < 4 at hj; omega)
  rw [same]
  rw [← wordcopy_elf_targets.1]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr slot, rfl⟩

theorem wordcopy_target_at {m : Mem} {i : Nat} (slot : i < 8)
    (bytes : ∀ j < 32, m (0x7d460 + BitVec.ofNat 64 j) =
      (Person.Program.Original.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0) :
    wordcopyTargets[i]? = some (wordcopyTarget m i) := by
  have same : wordcopyTarget m i =
      wordcopyTarget (fun a => (Person.Program.Original.elfL.byte a).getD 0) i := by
    unfold wordcopyTarget
    congr 1
    apply loadVal_congr
    apply Machine.readLE_congr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bytes (4 * i + j) (by change j < 4 at hj; omega)
  rw [same, ← wordcopy_elf_targets.1, List.getElem?_map]
  have inRange : i < (List.range 8).length := by simpa using slot
  rw [List.getElem?_eq_getElem inRange, List.getElem_range]
  rfl

theorem wordcopy_dispatch_target {m : Mem} {i : Nat} (slot : i < 8)
    (bytes : ∀ j < 32, m (0x7d460 + BitVec.ofNat 64 j) =
      (Person.Program.Original.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0) :
    MemcpyPC (wordcopyTarget m i) := by
  have checked : wordcopyTargets.all (fun x => memcpyPCs.contains x) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp checked _ (wordcopy_target_member slot bytes))

/-- The linked aligned-copy indirect jump uses the immutable dispatch table.
The cursor arithmetic of the branch selected here is verified separately. -/
theorem wordcopy_jump {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {a b c d : NoCompiler.ISA.RV64.Mixed.State} {i : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : a.integer.pc = 0xca9f8) (slot : i < 8)
    (row : a.integer.reg 15 = 0x7d460 + BitVec.ofNat 64 (4*i))
    (base : a.integer.reg 14 = 0x7d460)
    (bytes : ∀ j < 32, a.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
      (Person.Program.Original.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0)
    (loadWord : NoCompiler.ISA.RV64.Mixed.Step img P a b)
    (addBase : NoCompiler.ISA.RV64.Mixed.Step img P b c)
    (jump : NoCompiler.ISA.RV64.Mixed.Step img P c d) :
    d.integer.pc = wordcopyTarget a.integer.mem i ∧ MemcpyPC d.integer.pc := by
  have load := fixedIntegerStep (raw := (.compressed, 0x0000439c)) (i := .load .lw 15 15 0)
    image pc (by decide +kernel) (by decide) (by decide) loadWord
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec] at load
  split at load
  · injection load with loaded
    have bpc : b.integer.pc = 0xca9fa := by rw [← loaded]; exact congrArg (· + 2) pc
    have add := fixedIntegerStep (raw := (.compressed, 0x000097ba)) (i := .rop .add 15 15 14)
      image bpc (by decide +kernel) (by decide) (by decide) addBase
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, Option.map_some, Option.some.injEq] at add
    have cpc : c.integer.pc = 0xca9fc := by rw [← add]; exact congrArg (· + 2) bpc
    have addr : c.integer.reg 15 = wordcopyTarget a.integer.mem i := by
      rw [← add, ← loaded]
      simp only [State.setPc_reg, State.reg_setReg_same _ 15 _ (by decide),
        State.reg_setReg_other _ 15 _ 14 (by decide)]
      change loadVal .lw a.integer.mem (a.integer.reg 15 + (0 : Word)) + a.integer.reg 14 =
        wordcopyTarget a.integer.mem i
      have zero : a.integer.reg 15 + (0 : Word) = a.integer.reg 15 := by bv_omega
      rw [zero, row, base, wordcopyTarget, BitVec.add_comm]
    have execJump := fixedIntegerStep (raw := (.compressed, 0x00008782)) (i := .jalr 0 15 0)
      image cpc (by decide +kernel) (by decide) (by decide) jump
    have known := wordcopy_target_member slot bytes
    have maskCheck : wordcopyTargets.all (fun target => (target &&& ~~~(1#64)) == target) =
        true := by decide +kernel
    have mask := beq_iff_eq.mp (List.all_eq_true.mp maskCheck _ known)
    have alignCheck : wordcopyTargets.all (fun target => decide (aligned target 2)) =
        true := by decide +kernel
    have halfword := of_decide_eq_true (List.all_eq_true.mp alignCheck _ known)
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger] at execJump
    rw [addr] at execJump
    change (if aligned ((wordcopyTarget a.integer.mem i + (0 : Word)) &&& ~~~(1#64)) 2
      then some ((c.integer.setReg 0 (c.integer.pc + 2)).setPc
        ((wordcopyTarget a.integer.mem i + (0 : Word)) &&& ~~~(1#64))) else none) =
      some d.integer at execJump
    have zero : wordcopyTarget a.integer.mem i + (0 : Word) = wordcopyTarget a.integer.mem i := by bv_omega
    rw [zero, mask, ite_eq_left halfword] at execJump
    injection execJump with target
    refine ⟨?_, ?_⟩
    · rw [← target]
      rfl
    · rw [← target]
      exact wordcopy_dispatch_target slot bytes
  · cases load

#print axioms wordcopy_jump
#print axioms wordcopy_dispatch_target
#print axioms wordcopy_table_readOnly
#print axioms context_vtable_readOnly
#print axioms context_vtable_slots
#print axioms process_prefix_footprint
#print axioms prefix_step_frame
#print axioms process_prefix_frame

end Person.Program.Tensor.EvalFrame
