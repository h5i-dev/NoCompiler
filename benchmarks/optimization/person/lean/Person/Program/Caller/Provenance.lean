import Person.Program.Caller.HelperEdges

/-! # The provenance of ConvEval's return link and registered callback

The local provenance edges for ConvEval's return link and the registered callback: the runtime
context's construction and vtable, the conv call's save and restore, and the registration that
installs ConvEval. The interpreter's graph invariant connects these checked edges across calls and
protects the two saved words. -/

namespace Person.Program.Caller.Provenance
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Program.Caller.Plans
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

  rw [← memory, words] at h
  exact h.symm

def MicroContextVptr (s : State) (obj : Word) : Prop :=
  read64 s.mem obj = 0x60d78

def MicroContextLinked (s : State) (ctx obj : Word) : Prop :=
  read64 s.mem ctx = obj ∧ MicroContextVptr s obj

/-- The actual runtime constructor writes the read-only vtable address point
into the first word of the concrete context object. -/
theorem context_construct {s : State} (pc : s.pc = 0x895f8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix ContextCtor.code ContextCtor.domain s (fun t =>
      t.pc = s.reg 1 ∧ t.exit = none ∧ t.reg 10 = s.reg 10 ∧
      MicroContextVptr t (s.reg 10)) := by
  have shape : (outs ContextCtor.code ContextCtor.domain ContextCtor.cuts
      ContextCtor.fuel ContextCtor.entry ContextCtor.tree).all (fun o =>
      o.1.pc == none && Gen.get o.1 10 == .var 10 &&
      nf (.ld .ld o.1.mem (.var 10)) == .lit 0x60d78) = true := by decide +kernel
  refine fun _ _ run => consume (c := ContextCtor.code) (D := ContextCtor.domain)
    (cuts := ContextCtor.cuts) (fuel := ContextCtor.fuel) (tree := ContextCtor.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have h := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨pc', obj⟩, table⟩ := h
  have address := rep.1
  rw [pc'] at address
  exact ⟨address, rep.2.1, reg_of rep 10 obj, read_of_output (r := 10) rep table⟩

/-- The helper installs the concrete object in the TfLiteContext handle.
The object lives outside the word where the handle is written. -/
theorem context_publish {s : State} (pc : s.pc = 0x895f0) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) (object : MicroContextVptr s (s.reg 10))
    (separate : ∀ k < 8, 8 ≤ (s.reg 10 + BitVec.ofNat 64 k - s.reg 11).toNat) :
    Prefix ContextInit.code ContextInit.domain s (fun t =>
      t.pc = s.reg 1 ∧ t.exit = none ∧ MicroContextLinked t (s.reg 11) (s.reg 10)) := by
  have shape : (outs ContextInit.code ContextInit.domain ContextInit.cuts
      ContextInit.fuel ContextInit.entry ContextInit.tree).all (fun o =>
      o.1.pc == none && o.1.mem == .st 8 (.mvar 0) (.var 11) (.var 10) &&
      nf (.ld .ld o.1.mem (.var 11)) == .var 10) = true := by decide +kernel
  refine fun _ _ run => consume (c := ContextInit.code) (D := ContextInit.domain)
    (cuts := ContextInit.cuts) (fuel := ContextInit.fuel) (tree := ContextInit.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have h := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨pc', mem⟩, installed⟩ := h
  have address := rep.1
  rw [pc'] at address
  refine ⟨address, rep.2.1, read_of_output (r := 11) rep installed, ?_⟩
  have changed := rep.2.2.2.2.1
  rw [mem] at changed
  change t.mem = writeLE s.mem (s.reg 11) (s.reg 10).toNat 8 at changed
  unfold MicroContextVptr at object ⊢
  rw [changed, read64, readLE_writeLE_out _ _ _ _ separate, ← read64]
  exact object

private def contextObjectTerm : Tm := .ld .ld (.mvar 0) (.var 10)

private def contextLoadTerm (stub : ContextStub) : Tm :=
  .ld .ld (.mvar 0) (.rop .add (.ld .ld (.mvar 0) contextObjectTerm) (.lit stub.offset))

private noncomputable def contextStubCheck (stub : ContextStub) : Bool :=
  bindF (fetchG Person.Program.Original.getL 0x8341c) stub.code && unpatched stub.code &&
    (play stub.code stub.domain stub.cuts 3 stub.entry [] stub.tree).isSome &&
    (outs stub.code stub.domain stub.cuts 3 stub.entry stub.tree).all (fun o =>
      o.1.pc == some (stub.entry + 12) && Gen.get o.1 10 == contextObjectTerm &&
        o.1.mem == .mvar 0 && Gen.get o.1 6 == contextLoadTerm stub &&
        Gen.get o.1 1 == .var 1 && Gen.get o.1 2 == .var 2 && Gen.get o.1 11 == .var 11)

private theorem contextStubsChecked : contextStubs.all contextStubCheck = true := by decide +kernel

structure ContextStubTarget (stub : ContextStub) (s t : State) (obj : Word) : Prop where
  pc : t.pc = stub.entry + 12
  object : t.reg 10 = obj
  target : t.reg 6 = read64 s.mem (0x60d78 + stub.offset)
  mem : t.mem = s.mem

/-- Both virtual-call stubs load the object, its vtable, and the slot's
function pointer. The caller supplies the linked object's invariant. -/
theorem context_stub_effect {stub : ContextStub} {s : State} {obj : Word}
    (site : stub ∈ contextStubs) (pc : s.pc = stub.entry) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) (context : MicroContextLinked s (s.reg 10) obj) :
    bound stub.code ∧ Prefix stub.code stub.domain s (fun t => ContextStubTarget stub s t obj ∧ t.exit = none ∧
      t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧ t.reg 11 = s.reg 11) := by
  have cert := List.all_eq_true.mp contextStubsChecked stub site
  simp only [contextStubCheck, Bool.and_eq_true] at cert
  obtain ⟨⟨⟨binding, same⟩, accepted⟩, checked⟩ := cert
  have hlo : bindB Person.Program.Original.imgL stub.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    exact binding
  refine ⟨⟨hlo, bindFinal hlo same⟩, ?_⟩
  intro _ _ run
  refine consume (c := stub.code) (D := stub.domain) (cuts := stub.cuts) (fuel := 3)
    (tree := stub.tree) accepted pc live link ?_ run
  intro o member t rep
  have output := List.all_eq_true.mp checked o member
  simp only [Bool.and_eq_true, beq_iff_eq] at output
  obtain ⟨⟨⟨⟨⟨⟨atPc, objReg⟩, unchanged⟩, target⟩, ra⟩, sp⟩, a1⟩ := output
  have mem := rep.2.2.2.2.1
  rw [unchanged] at mem
  have objValue := reg_of rep 10 objReg
  change t.reg 10 = read64 s.mem (s.reg 10) at objValue
  have targetValue := reg_of rep 6 target
  change t.reg 6 = read64 s.mem (read64 s.mem (read64 s.mem (s.reg 10)) + stub.offset) at targetValue
  rw [context.1, context.2] at targetValue
  exact ⟨⟨pc_of_output rep atPc, objValue.trans context.1, targetValue, mem⟩,
    rep.2.1, reg_of rep 1 ra, reg_of rep 2 sp, reg_of rep 11 a1⟩

theorem context_stub {stub : ContextStub} {s : State} {obj : Word}
    (site : stub ∈ contextStubs) (pc : s.pc = stub.entry) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) (context : MicroContextLinked s (s.reg 10) obj) :
    bound stub.code ∧ Prefix stub.code stub.domain s (fun t => ContextStubTarget stub s t obj) := by
  obtain ⟨binding, checked⟩ := context_stub_effect site pc live link context
  refine ⟨binding, ?_⟩
  intro n t run
  obtain ⟨u, m, flags, steps, progress, suffix⟩ := checked run
  exact ⟨u, m, flags.1, steps, progress, suffix⟩

structure SavedConv (caller u : State) : Prop where
  pc : u.pc = 0x8b900
  live : u.exit = none
  sp : u.reg 2 = caller.reg 2 - 320
  link : read64 u.mem (u.reg 2 + 312) = caller.reg 1
  object : read64 u.mem (u.reg 2 + 304) = caller.reg 8

/-- The prologue stores the link and the dispatcher's s0 in distinct slots. -/
theorem conv_save {s : State} (pc : s.pc = 0x8b8f4) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) : Prefix ConvSave.code ConvSave.domain s (SavedConv s) := by
  let mem : Tm := .st 8 (.st 8 (.mvar 0) (addr 2 0xfffffffffffffff8) (.var 1))
    (addr 2 0xfffffffffffffff0) (.var 8)
  have shape : (outs ConvSave.code ConvSave.domain ConvSave.cuts ConvSave.fuel ConvSave.entry
      ConvSave.tree).all (fun o => o.1.pc == some 0x8b900 && o.1.mem == mem &&
        Gen.get o.1 2 == addr 2 0xfffffffffffffec0) = true := by decide +kernel
  refine fun _ _ run => consume (c := ConvSave.code) (D := ConvSave.domain) (cuts := ConvSave.cuts) (tree := ConvSave.tree) (fuel := ConvSave.fuel)
    (by decide +kernel) pc live link ?_ run
  intro o member u rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨atPc, memory⟩, stack⟩ := checked
  have stack' : u.reg 2 = s.reg 2 - 320 :=
    (reg_of rep 2 stack).trans (by
      change s.reg 2 + 0xfffffffffffffec0#64 = s.reg 2 - 320
      bv_omega)
  have saved : u.mem = writeLE (writeLE s.mem (s.reg 2 - 320 + BitVec.ofNat 64 312)
      (s.reg 1).toNat 8) (s.reg 2 - 320 + BitVec.ofNat 64 304) (s.reg 8).toNat 8 := by
    have h := rep.2.2.2.2.1
    rw [memory] at h
    change u.mem = writeLE (writeLE s.mem (s.reg 2 + 0xfffffffffffffff8#64)
      (s.reg 1).toNat 8) (s.reg 2 + 0xfffffffffffffff0#64) (s.reg 8).toNat 8 at h
    rw [h, show s.reg 2 + 0xfffffffffffffff8#64 = s.reg 2 - 320 + 312#64 by bv_omega,
      show s.reg 2 + 0xfffffffffffffff0#64 = s.reg 2 - 320 + 304#64 by bv_omega]
  refine ⟨pc_of_output rep atPc, rep.2.1, stack', ?_, ?_⟩
  · rw [saved, stack']
    change read64 (writeLE _ (s.reg 2 - 320 + BitVec.ofNat 64 304) _ 8)
      (s.reg 2 - 320 + BitVec.ofNat 64 312) = _
    rw [read64_writeLE_other _ _ _ (i := 312) (j := 304) (by decide) (by decide) (by decide)]
    exact read64_writeLE_same _ _ _
  · rw [saved, stack']
    exact read64_writeLE_same _ _ _

structure HotCallFacts (endPc endLink : Word) (s t : State) : Prop where
  pc : t.pc = endPc
  live : t.exit = none
  link : t.reg 1 = endLink
  sp : t.reg 2 = s.reg 2
  frame : ∀ i < 16, t.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
    s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i)

abbrev HotCall := HotCallFacts 0x8d3e8 0x8be18

/-- The final call setup in ConvEval writes only the outgoing argument
slots and establishes the return link for conv's typed entry. -/
theorem conv_call_setup {s : State} (pc : s.pc = 0x8bde0) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix ConvCallSetup.code ConvCallSetup.domain s (HotCallFacts 0x8be14 0x8ce10 s) := by
  have shape : (outs ConvCallSetup.code ConvCallSetup.domain ConvCallSetup.cuts ConvCallSetup.fuel
    ConvCallSetup.entry ConvCallSetup.tree).all (fun o =>
      o.1.pc == some 0x8be14 && Gen.get o.1 1 == .lit 0x8ce10 && Gen.get o.1 2 == .var 2 &&
      base o.1.mem == .mvar 0 && stores o.1.mem == [(.var 2, 8), (addr 2 8, 8), (addr 2 16, 8)]) =
      true := by decide +kernel
  refine fun _ _ run => consume (c := ConvCallSetup.code) (D := ConvCallSetup.domain)
    (cuts := ConvCallSetup.cuts) (fuel := ConvCallSetup.fuel) (tree := ConvCallSetup.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member u rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨pc', ra⟩, sp⟩, baseEq⟩, footprint⟩ := checked
  refine ⟨pc_of_output rep pc', rep.2.1, reg_of rep 1 ra, reg_of rep 2 sp, ?_⟩
  intro i hi
  have hm : u.mem = o.1.mem.M (Gen.entryEnv (M := mach ConvCallSetup.code) s) := rep.2.2.2.2.1
  rw [hm, M_of_not_stores, baseEq]
  · rfl
  · intro p hp
    rw [footprint] at hp
    have hnat : (BitVec.ofNat 64 i).toNat < 16 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · change 8 ≤ (s.reg 2 + 304 + BitVec.ofNat 64 i - s.reg 2).toNat
      bv_omega
    · change 8 ≤ (s.reg 2 + 304 + BitVec.ofNat 64 i - (s.reg 2 + 8)).toNat
      bv_omega
    · change 8 ≤ (s.reg 2 + 304 + BitVec.ofNat 64 i - (s.reg 2 + 16)).toNat
      bv_omega

structure RestoredConv (s u : State) : Prop where
  pc : u.pc = 0x8be48
  live : u.exit = none
  mem : u.mem = s.mem
  sp : u.reg 2 = s.reg 2 + 320
  link : u.reg 1 = read64 s.mem (s.reg 2 + 312)
  object : u.reg 8 = read64 s.mem (s.reg 2 + 304)
  a1 : u.reg 11 = s.reg 11

/-- The full epilogue restores the two words, and never assigns a1. -/
theorem conv_restore {s : State} (pc : s.pc = 0x8be18) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix ConvRestore.code ConvRestore.domain s (RestoredConv s) := by
  have shape : (outs ConvRestore.code ConvRestore.domain ConvRestore.cuts ConvRestore.fuel
    ConvRestore.entry ConvRestore.tree).all (fun o =>
      o.1.pc == some 0x8be48 && o.1.mem == .mvar 0 && Gen.get o.1 2 == addr 2 320 &&
      Gen.get o.1 1 == ld 2 312 && Gen.get o.1 8 == ld 2 304 &&
      Gen.get o.1 11 == .var 11) = true := by decide +kernel
  refine fun _ _ run => consume (c := ConvRestore.code) (D := ConvRestore.domain) (cuts := ConvRestore.cuts) (fuel := ConvRestore.fuel) (tree := ConvRestore.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member u rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨atPc, memEq⟩, sp⟩, ra⟩, base⟩, a1⟩ := checked
  have mem := rep.2.2.2.2.1
  rw [memEq] at mem
  exact ⟨pc_of_output rep atPc, rep.2.1, mem, reg_of rep 2 sp, reg_of rep 1 ra,
    reg_of rep 8 base, reg_of rep 11 a1⟩

/-- A saved caller slot is an exact eight-byte dependency of the restored
register. The intervening summary needs a frame only on these bytes. -/
theorem preserves_saved_word {before after : Mem} {a : Word}
    (frame : ∀ i < 8, after (a + BitVec.ofNat 64 i) = before (a + BitVec.ofNat 64 i)) :
    read64 after a = read64 before a := by
  unfold read64
  exact congrArg (BitVec.ofNat 64) (Machine.readLE_congr frame)

theorem restored_from_saved {caller saved before after : State}
    (push : SavedConv caller saved) (sameSp : before.reg 2 = saved.reg 2)
    (frame : ∀ i < 16, before.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i) =
      saved.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i))
    (pop : RestoredConv before after) :
    after.reg 1 = caller.reg 1 ∧ after.reg 8 = caller.reg 8 ∧ after.reg 2 = caller.reg 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pop.link, sameSp, ← push.link]
    apply preserves_saved_word
    intro i hi
    have atSlot : saved.reg 2 + 312 + BitVec.ofNat 64 i =
        saved.reg 2 + 304 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.ofNat_add]
      bv_omega
    rw [atSlot]
    exact frame _ (by omega)
  · rw [pop.object, sameSp, ← push.object]
    exact preserves_saved_word (fun i hi => frame i (by omega))
  · rw [pop.sp, sameSp, push.sp]
    bv_omega

/-- The graph loop selects the registration from the actual node field. -/
theorem select_registration {s : State} (pc : s.pc = 0x89ee8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix SelectRegistration.code SelectRegistration.domain s (fun t =>
      t.pc = 0x89eec ∧ t.exit = none ∧ t.mem = s.mem ∧
      t.reg 26 = read64 s.mem (s.reg 20 + 56)) := by
  have shape : (outs SelectRegistration.code SelectRegistration.domain SelectRegistration.cuts
    SelectRegistration.fuel SelectRegistration.entry SelectRegistration.tree).all (fun o =>
      o.1.pc == some 0x89eec && o.1.mem == .mvar 0 && Gen.get o.1 26 == ld 20 56) = true := by
    decide +kernel
  refine fun _ _ run => consume (c := SelectRegistration.code) (D := SelectRegistration.domain) (cuts := SelectRegistration.cuts) (fuel := SelectRegistration.fuel)
    (tree := SelectRegistration.tree) (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨atPc, memEq⟩, target⟩ := checked
  have mem := rep.2.2.2.2.1
  rw [memEq] at mem
  exact ⟨pc_of_output rep atPc, rep.2.1, mem, reg_of rep 26 target⟩

/-- At the dispatcher call, a2 holds the callback word of that registration. -/
theorem dispatcher_callback {s : State} (pc : s.pc = 0x89f34) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix DispatcherCallback.code DispatcherCallback.domain s (fun t =>
      t.pc = 0x89f40 ∧ t.exit = none ∧ t.mem = s.mem ∧
      t.reg 12 = read64 s.mem (s.reg 26 + 24)) := by
  have shape : (outs DispatcherCallback.code DispatcherCallback.domain DispatcherCallback.cuts
    DispatcherCallback.fuel DispatcherCallback.entry DispatcherCallback.tree).all (fun o =>
      o.1.pc == some 0x89f40 && o.1.mem == .mvar 0 && Gen.get o.1 12 == ld 26 24) = true := by
    decide +kernel
  refine fun _ _ run => consume (c := DispatcherCallback.code) (D := DispatcherCallback.domain) (cuts := DispatcherCallback.cuts) (fuel := DispatcherCallback.fuel)
    (tree := DispatcherCallback.tree) (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨atPc, memEq⟩, target⟩ := checked
  have mem := rep.2.2.2.2.1
  rw [memEq] at mem
  exact ⟨pc_of_output rep atPc, rep.2.1, mem, reg_of rep 12 target⟩

/-- Register_CONV_2D supplies ConvEval as the actual RegisterOp argument. -/
theorem register_conv_effect {s : State} (pc : s.pc = 0x8b8d0) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix RegisterConv.code RegisterConv.domain s (fun t =>
      t.pc = 0x8b8e4 ∧ t.exit = none ∧ t.reg 1 = 0x908e0 ∧
      t.reg 10 = s.reg 10 ∧ t.reg 13 = 0x8b8f4 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem) := by
  have shape : (outs RegisterConv.code RegisterConv.domain RegisterConv.cuts RegisterConv.fuel
    RegisterConv.entry RegisterConv.tree).all (fun o => o.1.pc == some 0x8b8e4 &&
      Gen.get o.1 1 == .lit 0x908e0 && Gen.get o.1 10 == .var 10 &&
      Gen.get o.1 13 == .lit 0x8b8f4 &&
      Gen.get o.1 2 == .var 2 && o.1.mem == .mvar 0) = true := by decide +kernel
  refine fun _ _ run => consume (c := RegisterConv.code) (D := RegisterConv.domain) (cuts := RegisterConv.cuts) (fuel := RegisterConv.fuel)
    (tree := RegisterConv.tree) (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨atPc, ra⟩, obj⟩, callback⟩, sp⟩, mem⟩ := checked
  have kept := rep.2.2.2.2.1
  rw [mem] at kept
  exact ⟨pc_of_output rep atPc, rep.2.1, reg_of rep 1 ra, reg_of rep 10 obj, reg_of rep 13 callback,
    reg_of rep 2 sp, kept⟩

theorem register_conv {s : State} (pc : s.pc = 0x8b8d0) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix RegisterConv.code RegisterConv.domain s (fun t =>
      t.pc = 0x8b8e4 ∧ t.exit = none ∧ t.reg 1 = 0x908e0 ∧
      t.reg 10 = s.reg 10 ∧ t.reg 13 = 0x8b8f4) := by
  intro n t run
  obtain ⟨u, m, ⟨entry, done, ra, obj, callback, _, _⟩, steps, progress, rest⟩ :=
    register_conv_effect pc live link run
  exact ⟨u, m, ⟨entry, done, ra, obj, callback⟩, steps, progress, rest⟩

def Registered (m : Mem) (object : Word) : Prop :=
  read64 m (object + 24) = 0x8b8f4

/-- RegisterOp reaches its return with ConvEval installed in the registration's offset
24. The stores after the callback field do not overlap that word. -/
theorem store_callback_effect {s : State} (pc : s.pc = 0x9095c) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) (fn : s.reg 13 = 0x8b8f4) :
    Prefix StoreCallback.code StoreCallback.domain s (fun t =>
      t.pc = 0x90978 ∧ t.exit = none ∧ t.reg 1 = s.reg 1 ∧ Registered t.mem (s.reg 10) ∧
      t.reg 2 = s.reg 2 ∧ ∀ x, 56 ≤ (x - s.reg 10).toNat → t.mem x = s.mem x) := by
  let stored : Tm := .st 8 (.st 8 (.st 8 (.st 8 (.mvar 0) (.var 10) (.var 11))
      (addr 10 8) (.var 14)) (addr 10 16) (.var 12)) (addr 10 24) (.var 13)
  let mem : Tm := .st 8 (.st 4 (.st 8 stored (addr 10 32) (.var 15))
      (addr 10 40) (.lit 0)) (addr 10 48) (.lit 0)
  have shape : (outs StoreCallback.code StoreCallback.domain StoreCallback.cuts StoreCallback.fuel
    StoreCallback.entry StoreCallback.tree).all (fun o =>
      o.1.pc == some 0x90978 && Gen.get o.1 1 == .var 1 && Gen.get o.1 2 == .var 2 && o.1.mem == mem) = true := by decide +kernel
  refine fun _ _ run => consume (c := StoreCallback.code) (D := StoreCallback.domain) (cuts := StoreCallback.cuts) (fuel := StoreCallback.fuel) (tree := StoreCallback.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  have eq := rep.2.2.2.2.1
  rw [checked.2] at eq
  refine ⟨pc_of_output rep checked.1.1.1, rep.2.1, reg_of rep 1 checked.1.1.2, ?_,
    reg_of rep 2 checked.1.2, ?_⟩
  · unfold Registered
    change t.mem = mem.M (Gen.entryEnv (M := mach StoreCallback.code) s) at eq
    rw [eq]
    let base := s.reg 10
    change read64 (writeLE (writeLE (writeLE (writeLE _ (base + BitVec.ofNat 64 24)
      (s.reg 13).toNat 8) (base + BitVec.ofNat 64 32) (s.reg 15).toNat 8)
      (base + BitVec.ofNat 64 40) 0 4) (base + BitVec.ofNat 64 48) 0 8)
      (base + BitVec.ofNat 64 24) = _
    rw [read64_writeLE_other _ _ _ (i := 24) (j := 48) (by decide) (by decide) (by decide)]
    have outside {m : Mem} :
        read64 (writeLE m (base + BitVec.ofNat 64 40) 0 4) (base + BitVec.ofNat 64 24) =
          read64 m (base + BitVec.ofNat 64 24) := by
      unfold read64
      rw [readLE_writeLE_out]
      intro i hi
      have off : base + BitVec.ofNat 64 24 + BitVec.ofNat 64 i - (base + BitVec.ofNat 64 40) =
          BitVec.ofNat 64 i - 16#64 := by bv_omega
      rw [off, BitVec.toNat_sub]
      have small : i < 2 ^ 64 := by omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      omega
    rw [outside, read64_writeLE_other _ _ _ (i := 24) (j := 32) (by decide) (by decide) (by decide)]
    exact (read64_writeLE_same _ _ _).trans fn

  · intro x away
    change t.mem = mem.M (Gen.entryEnv (M := mach StoreCallback.code) s) at eq
    rw [eq]
    let b := s.reg 10
    have miss (m : Mem) (value : Nat) {off width : Nat} (bounds : off + width ≤ 56) :
        writeLE m (b + BitVec.ofNat 64 off) value width x = m x := by
      apply Machine.writeLE_other
      have move : x - (b + BitVec.ofNat 64 off) = (x - b) - BitVec.ofNat 64 off := by bv_omega
      rw [move]
      have fits : (BitVec.ofNat 64 off).toNat = off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)]
      rw [BitVec.toNat_sub, fits]
      change 56 ≤ (x - b).toNat at away
      omega
    change (writeLE (writeLE (writeLE (writeLE (writeLE (writeLE (writeLE s.mem
        b _ 8) (b + BitVec.ofNat 64 8) _ 8)
        (b + BitVec.ofNat 64 16) _ 8) (b + BitVec.ofNat 64 24) _ 8)
        (b + BitVec.ofNat 64 32) _ 8) (b + BitVec.ofNat 64 40) _ 4)
        (b + BitVec.ofNat 64 48) _ 8) x = _
    simp only [miss _ _ (off := 48) (width := 8) (by decide), miss _ _ (off := 40) (width := 4) (by decide),
      miss _ _ (off := 32) (width := 8) (by decide), miss _ _ (off := 24) (width := 8) (by decide),
      miss _ _ (off := 16) (width := 8) (by decide), miss _ _ (off := 8) (width := 8) (by decide)]
    exact Machine.writeLE_other _ _ _ _ _ (by change 8 ≤ (x - s.reg 10).toNat; omega)

theorem store_callback {s : State} (pc : s.pc = 0x9095c) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) (fn : s.reg 13 = 0x8b8f4) :
    Prefix StoreCallback.code StoreCallback.domain s (fun t =>
      t.pc = 0x90978 ∧ t.exit = none ∧ t.reg 1 = s.reg 1 ∧ Registered t.mem (s.reg 10)) := by
  intro n t run
  obtain ⟨u, m, ⟨entry, done, ra, registered, _, _⟩, steps, progress, rest⟩ :=
    store_callback_effect pc live link fn run
  exact ⟨u, m, ⟨entry, done, ra, registered⟩, steps, progress, rest⟩

theorem dispatcher_link_words :
    Person.Program.Original.imgL.fetch 0x89f40 = some (.ordinary, 0x000600e7) ∧
    Person.ConvHot.imgR.fetch 0x89f40 = some (.ordinary, 0x000600e7) := by
  have old : Person.Program.Original.imgL.fetch 0x89f40 = some (.ordinary, 0x000600e7) := by
    rw [Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨old, (Person.ConvHot.hfetch _ (by decide +kernel) (by decide +kernel)).symm.trans old⟩

/-- Any genuine graph-dispatcher call establishes the same link. Its target
does not participate in computing that link or changing s0. -/
theorem dispatcher_link_step {img : NoCompiler.ISA.RV64.Mixed.Image} {s t : NoCompiler.ISA.RV64.Mixed.State} {P : Perm}
    (fetch : img.fetch 0x89f40 = some (.ordinary, 0x000600e7))
    (pc : s.integer.pc = 0x89f40) (step : NoCompiler.ISA.RV64.Mixed.Step img P s t) :
    t.integer.reg 1 = 0x89f44 ∧ t.integer.reg 8 = s.integer.reg 8 ∧
      t.integer.reg 2 = s.integer.reg 2 := by
  have read : img.fetch s.integer.pc = some (.ordinary, 0x000600e7) := pc ▸ fetch
  cases step with
  | @exec raw op fetched decoded live allowed effect =>
    have rawEq := Option.some.inj (fetched.symm.trans read)
    subst raw
    have opEq : op = .integer (.jalr 1 12 0) := Option.some.inj (decoded.symm.trans rfl)
    subst op
    let target := (s.integer.reg 12 + (0 : BitVec 12).signExtend 64) &&& ~~~(1 : Word)
    have align : aligned target 2 := NoCompiler.ISA.RV64.Lowering.Mixed.aligned_and_not1 _
    have execCall : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer (.jalr 1 12 0)) s =
        some {s with integer := (s.integer.setReg 1 0x89f44).setPc target} := by
      simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, pc]
      rw [ite_eq_left align]
      rfl
    have same := Option.some.inj (effect.symm.trans execCall)
    subst t
    simp [State.reg, State.setReg, State.setPc, State.upd]

theorem registered_frame {before after : Mem} {object : Word}
    (registered : Registered before object)
    (frame : ∀ i < 8, after (object + 24 + BitVec.ofNat 64 i) =
      before (object + 24 + BitVec.ofNat 64 i)) :
    Registered after object :=
  (preserves_saved_word frame).trans registered

#print axioms context_stub
#print axioms contextCtor_bound
#print axioms contextInit_bound
#print axioms context_construct
#print axioms context_publish
#print axioms helper_entry
#print axioms shapeEnter_bound
#print axioms shapeRestore_bound
#print axioms shape_prepare
#print axioms ShapeMemcpyEntry.length_of_dims
#print axioms shape_enter_memcpy
#print axioms shape_restore
#print axioms quantizedSetup_bound
#print axioms runtimePadding_bound
#print axioms quantizedRestore_bound
#print axioms quantized_setup
#print axioms runtime_padding
#print axioms quantized_restore
#print axioms convSave_bound
#print axioms convRestore_bound
#print axioms selectRegistration_bound
#print axioms dispatcherCallback_bound
#print axioms registerConv_bound
#print axioms storeCallback_bound
#print axioms convCallSetup_bound
#print axioms conv_call_setup
#print axioms conv_save
#print axioms conv_restore
#print axioms restored_from_saved
#print axioms select_registration
#print axioms dispatcher_callback
#print axioms register_conv
#print axioms store_callback
#print axioms registered_frame
#print axioms dispatcher_link_step

end Person.Program.Caller.Provenance
