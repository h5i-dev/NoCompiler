import Person.Program.Caller.Plans
import Person.Program.Caller.Evidence
import NoCompiler.Core.ReplaySummary
import NoCompiler.Deployment.Linux.Observable
import NoCompiler.ISA.RV64.Rel.MixedBlock

/-! The local provenance edges for ConvEval's return link and the registered
callback. The interpreter's graph invariant connects these checked edges
across calls and protects the two saved words. -/
namespace Person.Program.Caller.Provenance

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Program.Caller.Plans

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def unpatched (c : Code) : Bool :=
  (List.range c.words.size).all fun i =>
    let p := c.base + BitVec.ofNat 64 (4 * i)
    decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)

private theorem bindFinal {c : Code}
    (orig : bindB Person.Orig.imgL c = true) (same : unpatched c = true) :
    bindB Person.ConvHot.imgR c = true := by
  rw [bindB_eq] at orig ⊢
  rw [bindF_congr (g := Person.Orig.imgL.fetch) (fun i hi => ?_), orig]
  have h := of_decide_eq_true (List.all_eq_true.mp same i (List.mem_range.mpr hi))
  exact (Person.ConvHot.hfetch _ h.1 h.2).symm

def bound (code : Code) : Prop :=
  bindB Person.Orig.imgL code = true ∧ bindB Person.ConvHot.imgR code = true

theorem convSave_bound : bound ConvSave.code := by
  have h : bindB Person.Orig.imgL ConvSave.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem convRestore_bound : bound ConvRestore.code := by
  have h : bindB Person.Orig.imgL ConvRestore.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem selectRegistration_bound : bound SelectRegistration.code := by
  have h : bindB Person.Orig.imgL SelectRegistration.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem dispatcherCallback_bound : bound DispatcherCallback.code := by
  have h : bindB Person.Orig.imgL DispatcherCallback.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem registerConv_bound : bound RegisterConv.code := by
  have h : bindB Person.Orig.imgL RegisterConv.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem storeCallback_bound : bound StoreCallback.code := by
  have h : bindB Person.Orig.imgL StoreCallback.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem convCallSetup_bound : bound ConvCallSetup.code := by
  have h : bindB Person.Orig.imgL ConvCallSetup.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem quantizedSetup_bound : bound QuantizedSetup.code := by
  have h : bindB Person.Orig.imgL QuantizedSetup.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem runtimePadding_bound : bound RuntimePadding.code := by
  have h : bindB Person.Orig.imgL RuntimePadding.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem quantizedRestore_bound : bound QuantizedRestore.code := by
  have h : bindB Person.Orig.imgL QuantizedRestore.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem shapeEnter_bound : bound ShapeEnter.code := by
  have h : bindB Person.Orig.imgL ShapeEnter.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem shapeRestore_bound : bound ShapeRestore.code := by
  have h : bindB Person.Orig.imgL ShapeRestore.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem contextCtor_bound : bound ContextCtor.code := by
  have h : bindB Person.Orig.imgL ContextCtor.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem contextInit_bound : bound ContextInit.code := by
  have h : bindB Person.Orig.imgL ContextInit.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

abbrev Prefix (code : Code) (domain : Dom) :=
  Core.ReplayPrefixOn (ReplaceCtxRV64.stepOf code) (inDom domain) (inDom domain)

private def outs (c : Code) (D : Dom) (cuts : List (Word × Nat)) (fuel : Nat)
    (entry : Word) (tree : Replay) : List (Side × Path) :=
  (play c D cuts fuel entry [] tree).getD []

private theorem consume {c : Code} {D : Dom} {cuts : List (Word × Nat)} {fuel : Nat}
    {entry : Word} {tree : Replay} {s : State} {Post : State → Prop}
    (checked : (play c D cuts fuel entry [] tree).isSome = true)
    (pc : s.pc = entry) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (verify : ∀ o ∈ outs c D cuts fuel entry tree, ∀ t,
      Rep (mach c) 1 (Gen.entryEnv (M := mach c) s) o.1 t → Post t) :
    Prefix c D s Post := by
  intro n f run
  have rep := Gen.entrySide_rep (M := mach c) 1 s entry pc live trivial
  obtain ⟨u, m, post, taken, tail, lt⟩ := applyPlan
    (fun _ _ h => h) checked rep link (by simp [Path.Holds]) run
    (fun o ho _ t h => verify o ho t h)
  exact ⟨u, m, post, taken, lt, tail⟩

private theorem reg_of {c : Code} {o : Side × Path} {s t : State}
    (rep : Rep (mach c) 1 (Gen.entryEnv (M := mach c) s) o.1 t)
    (r : Reg) {value : Tm} (eq : Gen.get o.1 r.val = value) :
    t.reg r = value.W (Gen.entryEnv (M := mach c) s) := by
  have h := rep.2.2.1 _ r.isLt
  rw [eq] at h
  change NoCompiler.Rel.regN t r.val = _ at h
  simpa only [NoCompiler.Rel.regN, r.isLt, dite_true] using h

private def addr (reg : Nat) (off : Word) : Tm := .rop .add (.var reg) (.lit off)
private def ld (reg : Nat) (off : Word) : Tm := .ld .ld (.mvar 0) (addr reg off)

private def fitsStore (r : Nat) (lo : Word) (size : Nat) (p : Tm × Nat) : Bool :=
  match p.1 with
  | .var k => k == r && decide ((0 - lo).toNat + p.2 ≤ size)
  | .rop .add (.var k) (.lit off) => k == r && decide ((off - lo).toNat + p.2 ≤ size)
  | _ => false

private theorem coversStore {c : Code} {s : State} {r : Reg} {lo x : Word} {size : Nat}
    {p : Tm × Nat}
    (inside : fitsStore r.val lo size p = true)
    (outside : size ≤ (x - (s.reg r + lo)).toNat) :
    p.2 ≤ (x - p.1.W (Gen.entryEnv (M := mach c) s)).toNat := by
  obtain ⟨term, width⟩ := p
  have aux (off : Word) (small : (off - lo).toNat + width ≤ size) :
      width ≤ (x - (s.reg r + off)).toNat := by
    have eq : x - (s.reg r + off) = (x - (s.reg r + lo)) - (off - lo) := by bv_omega
    rw [eq]
    bv_omega
  have saved : (Gen.entryEnv (M := mach c) s).w r.val = s.reg r := by
    change Gen.regN (M := mach c) s r.val = s.reg r
    simp only [Gen.regN, r.isLt, ite_true]
    change NoCompiler.Rel.regN s r.val = s.reg r
    simp only [NoCompiler.Rel.regN, r.isLt, dite_true]
  unfold fitsStore at inside
  split at inside
  · rename_i k termEq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at inside
    obtain ⟨regEq, small⟩ := inside
    change term = .var k at termEq
    rw [termEq, regEq]
    change width ≤ (x - (Gen.entryEnv (M := mach c) s).w r.val).toNat
    rw [saved]
    have fact := aux 0 small
    have zero : s.reg r + (0 : Word) = s.reg r := by bv_omega
    rwa [zero] at fact
  · rename_i k off termEq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at inside
    obtain ⟨regEq, small⟩ := inside
    change term = .rop .add (.var k) (.lit off) at termEq
    rw [termEq, regEq]
    change width ≤ (x - ((Gen.entryEnv (M := mach c) s).w r.val + off)).toNat
    rw [saved]
    exact aux off small
  · contradiction

private theorem endpointFrame {c : Code} {o : Side × Path} {s t : State} {x : Word}
    (rep : Rep (mach c) 1 (Gen.entryEnv (M := mach c) s) o.1 t)
    (root : base o.1.mem = .mvar 0)
    (cover : ∀ p ∈ stores o.1.mem, p.2 ≤ (x - p.1.W (Gen.entryEnv (M := mach c) s)).toNat) :
    t.mem x = s.mem x := by
  have hm : t.mem = o.1.mem.M (Gen.entryEnv (M := mach c) s) := rep.2.2.2.2.1
  rw [hm, M_of_not_stores _ _ _ cover, root]
  rfl

structure QuantizedSetupFacts (s t : State) : Prop where
  pc : t.pc = 0x8dde8
  live : t.exit = none
  sp : t.reg 2 = s.reg 2 - 32
  link : t.reg 1 = 0x90de4
  out : t.reg 9 = s.reg 10
  frame : ∀ x, 32 ≤ (x - (s.reg 2 - 32)).toNat →
    48 ≤ (x - s.reg 10).toNat → t.mem x = s.mem x

/-- ConvParamsQuantized enters the verified padding helper after writing only
its own stack and the first fields of the outgoing 48-byte record. -/
theorem quantized_setup {s : State} (pc : s.pc = 0x8dd8c) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix QuantizedSetup.code QuantizedSetup.domain s (QuantizedSetupFacts s) := by
  have shape : (outs QuantizedSetup.code QuantizedSetup.domain QuantizedSetup.cuts
      QuantizedSetup.fuel QuantizedSetup.entry QuantizedSetup.tree).all (fun o =>
      o.1.pc == some 0x8dde8 && Gen.get o.1 2 == addr 2 (-32) &&
      Gen.get o.1 1 == .lit 0x90de4 && Gen.get o.1 9 == .var 10 &&
      base o.1.mem == .mvar 0 && (stores o.1.mem).all (fun p =>
        fitsStore 2 (-32) 32 p || fitsStore 10 0 48 p)) = true := by decide +kernel
  refine fun _ _ run => consume (c := QuantizedSetup.code) (D := QuantizedSetup.domain)
    (cuts := QuantizedSetup.cuts) (fuel := QuantizedSetup.fuel) (tree := QuantizedSetup.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member u rep
  have h := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨pc', sp⟩, ra⟩, out⟩, root⟩, writes⟩ := h
  refine ⟨pc_of_output rep pc', rep.2.1, ?_, reg_of rep 1 ra, reg_of rep 9 out, ?_⟩
  · have h := reg_of rep 2 sp
    change u.reg 2 = s.reg 2 + (-32#64) at h
    bv_omega
  · intro x stack dest
    refine endpointFrame rep root fun p hp => ?_
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp writes p hp) with fit | fit
    · exact coversStore (r := 2) (lo := -32) (size := 32) fit (by
        change 32 ≤ (x - (s.reg 2 + (-32#64))).toNat
        have eq : s.reg 2 + (-32#64) = s.reg 2 - 32 := by bv_omega
        rw [eq]
        exact stack)
    · exact coversStore (r := 10) (lo := 0) (size := 48) fit (by simpa using dest)

structure RuntimePaddingFacts (s t : State) : Prop where
  pc : t.pc = 0x90a2c
  live : t.exit = none
  sp : t.reg 2 = s.reg 2
  link : t.reg 1 = s.reg 1
  out : t.reg 9 = s.reg 9
  mem : t.mem = s.mem

theorem runtime_padding {s : State} (pc : s.pc = 0x90a14) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix RuntimePadding.code RuntimePadding.domain s (RuntimePaddingFacts s) := by
  have shape : (outs RuntimePadding.code RuntimePadding.domain RuntimePadding.cuts
      RuntimePadding.fuel RuntimePadding.entry RuntimePadding.tree).all (fun o =>
      o.1.pc == some 0x90a2c && Gen.get o.1 2 == .var 2 && Gen.get o.1 1 == .var 1 && Gen.get o.1 9 == .var 9 &&
      o.1.mem == .mvar 0) = true := by decide +kernel
  refine fun _ _ run => consume (c := RuntimePadding.code) (D := RuntimePadding.domain)
    (cuts := RuntimePadding.cuts) (fuel := RuntimePadding.fuel) (tree := RuntimePadding.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member u rep
  have h := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨pc', sp⟩, ra⟩, out⟩, mem⟩ := h
  have saved := rep.2.2.2.2.1
  rw [mem] at saved
  exact ⟨pc_of_output rep pc', rep.2.1, reg_of rep 2 sp, reg_of rep 1 ra, reg_of rep 9 out, saved⟩

structure QuantizedRestoreFacts (s t : State) : Prop where
  pc : t.pc = 0x8de44
  live : t.exit = none
  sp : t.reg 2 = s.reg 2 + 32
  frame : ∀ x, 48 ≤ (x - s.reg 9).toNat → t.mem x = s.mem x

theorem quantized_restore {s : State} (pc : s.pc = 0x8ddec) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix QuantizedRestore.code QuantizedRestore.domain s (QuantizedRestoreFacts s) := by
  have shape : (outs QuantizedRestore.code QuantizedRestore.domain QuantizedRestore.cuts
      QuantizedRestore.fuel QuantizedRestore.entry QuantizedRestore.tree).all (fun o =>
      o.1.pc == some 0x8de44 && Gen.get o.1 2 == addr 2 32 &&
      base o.1.mem == .mvar 0 && (stores o.1.mem).all (fitsStore 9 0 48)) = true := by
    decide +kernel
  refine fun _ _ run => consume (c := QuantizedRestore.code) (D := QuantizedRestore.domain)
    (cuts := QuantizedRestore.cuts) (fuel := QuantizedRestore.fuel) (tree := QuantizedRestore.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member u rep
  have h := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨pc', sp⟩, root⟩, writes⟩ := h
  refine ⟨pc_of_output rep pc', rep.2.1, reg_of rep 2 sp, ?_⟩
  intro x outside
  refine endpointFrame rep root fun p hp => ?_
  exact coversStore (r := 9) (lo := 0) (size := 48) (List.all_eq_true.mp writes p hp)
    (by simpa using outside)

private def helperFactsOk (call : HelperCall) : Bool :=
  (play call.code call.domain call.cuts call.code.words.size call.code.base [] call.tree).isSome &&
    (outs call.code call.domain call.cuts call.code.words.size call.code.base call.tree).all (fun o =>
      o.1.pc == some call.target && o.1.mem == .mvar 0 && Gen.get o.1 2 == .var 2 &&
      Gen.get o.1 10 == addr 2 (BitVec.ofNat 64 call.outputOffset) &&
      Gen.get o.1 1 == .lit (call.code.base + BitVec.ofNat 64 (4 * call.code.words.size)))

private noncomputable def helperCheck (call : HelperCall) : Bool :=
  bindF (fetchG Person.Orig.getL 0x8341c) call.code && unpatched call.code &&
    helperFactsOk call && decide (call.outputOffset ≤ 192)

private theorem helperCallsChecked : helperCalls.all helperCheck = true := by decide +kernel

structure HelperEntry (call : HelperCall) (s t : State) : Prop where
  pc : t.pc = call.target
  live : t.exit = none
  sp : t.reg 2 = s.reg 2
  args : t.reg 10 = s.reg 2 + BitVec.ofNat 64 call.outputOffset
  link : t.reg 1 = call.code.base + BitVec.ofNat 64 (4 * call.code.words.size)
  mem : t.mem = s.mem

/-- All actual direct calls to GetTensorShape and ConvParamsQuantized from
ConvEval establish their output address as one of its local stack slots. -/
theorem helper_entry {call : HelperCall} {s : State} (atSite : call ∈ helperCalls)
    (pc : s.pc = call.code.base) (live : s.exit = none) (link : aligned (s.reg 1) 4) :
    bound call.code ∧ call.outputOffset ≤ 192 ∧
      Prefix call.code call.domain s (HelperEntry call s) := by
  have checked := List.all_eq_true.mp helperCallsChecked call atSite
  simp only [helperCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨binding, same⟩, facts⟩, offset⟩ := checked
  have hlo : bindB Person.Orig.imgL call.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    exact binding
  simp only [helperFactsOk, Bool.and_eq_true] at facts
  refine ⟨⟨hlo, bindFinal hlo same⟩, offset, ?_⟩
  intro n finish run
  refine consume (c := call.code) (D := call.domain) (cuts := call.cuts)
    (fuel := call.code.words.size) (tree := call.tree) facts.1 pc live link ?_ run
  intro o member t rep
  have out := List.all_eq_true.mp facts.2 o member
  simp only [Bool.and_eq_true, beq_iff_eq] at out
  obtain ⟨⟨⟨⟨atPc, memory⟩, sp⟩, args⟩, ra⟩ := out
  have mem := rep.2.2.2.2.1
  rw [memory] at mem
  exact ⟨pc_of_output rep atPc, rep.2.1, reg_of rep 2 sp, reg_of rep 10 args,
    reg_of rep 1 ra, mem⟩

private def shapeSavedTerm : Tm := .st 8 (.mvar 0) (addr 2 (-8)) (.var 1)
private def shapeDimsTerm : Tm := .ld .ld shapeSavedTerm (addr 11 8)
private def shapeBytesTerm : Tm := .rop .mul (.lit 4) (.ld .lw shapeSavedTerm shapeDimsTerm)

private def shapeSavedMem (s : State) : Mem :=
  writeLE s.mem (s.reg 2 - 8) (s.reg 1).toNat 8

private def shapeResultTerm (value : Tm) : Tm := .st 4 shapeSavedTerm (.var 10) value

private theorem shape_link_after_header {s : State} {v : Nat}
    (separate : ∀ i < 8, 4 ≤ (s.reg 2 - 8 + BitVec.ofNat 64 i - s.reg 10).toNat) :
    loadVal .ld (writeLE (shapeSavedMem s) (s.reg 10) v 4) (s.reg 2 - 8) = s.reg 1 := by
  unfold loadVal read64 shapeSavedMem
  rw [readLE_writeLE_out _ _ _ _ separate]
  have saved := readLE_writeLE_in s.mem (s.reg 2 - 8) (s.reg 1).toNat
    (by decide : 0 + 8 ≤ 8) (by decide)
  have address : s.reg 2 - 8 + BitVec.ofNat 64 0 = s.reg 2 - 8 := BitVec.add_zero _
  rw [address] at saved
  rw [saved]
  simp only [Nat.pow_zero, Nat.div_one]
  rw [show (256 : Nat)^8 = 2^64 by decide, Nat.mod_eq_of_lt (s.reg 1).isLt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

def shapeDimsPointer (s : State) : Word :=
  loadVal .ld (shapeSavedMem s) (s.reg 11 + 8)

def shapeBytes (s : State) : Word :=
  4 * loadVal .lw (shapeSavedMem s) (shapeDimsPointer s)

structure ShapeBeforeMemcpy (s t : State) : Prop where
  pc : t.pc = 0x909f4
  live : t.exit = none
  sp : t.reg 2 = s.reg 2 - 16
  dst : t.reg 10 = s.reg 10 + 4
  src : t.reg 11 = shapeDimsPointer s + 4
  bytes : t.reg 12 = shapeBytes s
  targetBase : t.reg 1 = 0xc99f0
  savedLink : (∀ i < 8, 4 ≤ (s.reg 2 - 8 + BitVec.ofNat 64 i - s.reg 10).toNat) →
    loadVal .ld t.mem (s.reg 2 - 8) = s.reg 1

structure ShapePrep (s t : State) : Prop where
  frame : ∀ x, 16 ≤ (x - (s.reg 2 - 16)).toNat →
    4 ≤ (x - s.reg 10).toNat → t.mem x = s.mem x
  next : (t.pc = 0x90a10 ∧ t.exit = none ∧ t.reg 2 = s.reg 2 ∧
    ((∀ i < 8, 4 ≤ (s.reg 2 - 8 + BitVec.ofNat 64 i - s.reg 10).toNat) →
      t.reg 1 = s.reg 1)) ∨ ShapeBeforeMemcpy s t

/-- Shape preparation affects one header word and its stack. The non-null
path exposes the actual length passed to libc memcpy. -/
theorem shape_prepare {s : State} (pc : s.pc = 0x909c8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) : Prefix ShapeEnter.code ShapeEnter.domain s (ShapePrep s) := by
  have shape : (outs ShapeEnter.code ShapeEnter.domain ShapeEnter.cuts ShapeEnter.fuel
      ShapeEnter.entry ShapeEnter.tree).all (fun o =>
      base o.1.mem == .mvar 0 && (stores o.1.mem).all (fun p =>
        fitsStore 2 (-16) 16 p || fitsStore 10 0 4 p) &&
      ((o.1.pc == some 0x90a10 && Gen.get o.1 2 == .var 2 &&
        Gen.get o.1 1 == .ld .ld (shapeResultTerm (.lit 0)) (addr 2 (-8))) ||
       (o.1.pc == some 0x909f4 && Gen.get o.1 2 == addr 2 (-16) &&
        Gen.get o.1 1 == .lit 0xc99f0 && Gen.get o.1 10 == addr 10 4 &&
        Gen.get o.1 11 == .rop .add shapeDimsTerm (.lit 4) &&
        Gen.get o.1 12 == shapeBytesTerm &&
        o.1.mem == shapeResultTerm (.ld .lw shapeSavedTerm shapeDimsTerm)))) = true := by decide +kernel
  refine fun _ _ run => consume (c := ShapeEnter.code) (D := ShapeEnter.domain)
    (cuts := ShapeEnter.cuts) (fuel := ShapeEnter.fuel) (tree := ShapeEnter.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have h := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨root, writes⟩, cases⟩ := h
  refine ⟨?_, ?_⟩
  · intro x scratch record
    refine endpointFrame rep root fun p hp => ?_
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp writes p hp) with fit | fit
    · exact coversStore (r := 2) (lo := -16) (size := 16) fit (by
        change 16 ≤ (x - (s.reg 2 + (-16#64))).toNat
        have e : s.reg 2 + (-16#64) = s.reg 2 - 16 := by bv_omega
        rw [e]
        exact scratch)
    · exact coversStore (r := 10) (lo := 0) (size := 4) fit (by simpa using record)
  · rcases cases with ⟨⟨pc', sp⟩, ra⟩ | ⟨⟨⟨⟨⟨⟨pc', sp⟩, ra⟩, dst⟩, src⟩, bytes⟩, mem⟩
    · refine .inl ⟨pc_of_output rep pc', rep.2.1, reg_of rep 2 sp, ?_⟩
      intro separate
      have actual := reg_of rep 1 ra
      change t.reg 1 = loadVal .ld (writeLE
        (writeLE s.mem (s.reg 2 + (-8#64)) (s.reg 1).toNat 8) (s.reg 10) 0 4)
        (s.reg 2 + (-8#64)) at actual
      have offset : s.reg 2 + (-8#64) = s.reg 2 - 8 := (BitVec.sub_eq_add_neg _ _).symm
      rw [actual, offset]
      exact shape_link_after_header separate
    · have top := reg_of rep 2 sp
      change t.reg 2 = s.reg 2 + (-16#64) at top
      refine .inr ⟨pc_of_output rep pc', rep.2.1, by bv_omega, reg_of rep 10 dst, ?_, ?_,
        reg_of rep 1 ra, ?_⟩
      · have result := reg_of rep 11 src
        change t.reg 11 = loadVal .ld (writeLE s.mem (s.reg 2 + (-8#64))
          (s.reg 1).toNat 8) (s.reg 11 + 8) + 4 at result
        have e : s.reg 2 + (-8#64) = s.reg 2 - 8 := by bv_omega
        rw [e] at result
        exact result
      · have result := reg_of rep 12 bytes
        change t.reg 12 = 4 * loadVal .lw (writeLE s.mem (s.reg 2 + (-8#64))
          (s.reg 1).toNat 8) (loadVal .ld (writeLE s.mem (s.reg 2 + (-8#64))
            (s.reg 1).toNat 8) (s.reg 11 + 8)) at result
        have e : s.reg 2 + (-8#64) = s.reg 2 - 8 := by bv_omega
        rw [e] at result
        exact result
      · intro separate
        have actual : t.mem = o.1.mem.M (Gen.entryEnv (M := mach ShapeEnter.code) s) :=
          rep.2.2.2.2.1
        rw [actual, mem]
        change loadVal .ld (writeLE
          (writeLE s.mem (s.reg 2 + (-8#64)) (s.reg 1).toNat 8) (s.reg 10) _ 4)
          (s.reg 2 - 8) = s.reg 1
        have offset : s.reg 2 + (-8#64) = s.reg 2 - 8 := (BitVec.sub_eq_add_neg _ _).symm
        rw [offset]
        exact shape_link_after_header separate

private theorem fixedWidthEffect {s t : State} {i : Instr}
    (run : RV64Mixed.execInteger .ordinary i s = some t)
    (a : aligned t.pc 4) : NoCompiler.exec i s = some t := by
  cases i <;> simp only [RV64Mixed.execInteger, RV64Mixed.Width.bytes, NoCompiler.exec,
    NoCompiler.jumpTo, Option.map_some, Option.map_none] at run ⊢
  all_goals repeat' (first | contradiction | split at run)
  all_goals try simp only [Option.map_some, Option.some.injEq] at run
  all_goals try (subst t; simp_all [State.setPc])
  all_goals done

private def shapePrepIndices : List Nat := List.range 11 ++ [15, 16, 17]

private def shapePrepPc (k : Nat) : Word := 0x909c8 + BitVec.ofNat 64 (4*k)

private def shapePrepRow (k : Nat) : Bool := Id.run do
  let pc := shapePrepPc k
  let some i := ShapeEnter.code.instr pc | return false
  let some pcs := staticSuccs pc .ordinary (.integer i) | return false
  return pcs.all (fun p => decide (aligned p 4))

private theorem shapePrepChecked : shapePrepIndices.all shapePrepRow = true := by decide +kernel

private theorem shapePrepIndex {s : State} (inside : inDom ShapeEnter.domain s)
    (alignedPc : aligned s.pc 4) :
    ∃ k ∈ shapePrepIndices, s.pc = shapePrepPc k := by
  let d := (s.pc - 0x909c8).toNat
  have regions : d < 44 ∨ (s.pc - 0x90a04).toNat < 12 := by
    simpa [inDom, Shared.Dom.mem, Shared.Region.mem, ShapeEnter.domain, d] using inside.1
  have bounds : d < 44 ∨ (60 ≤ d ∧ d < 72) := by
    rcases regions with h | h
    · exact .inl h
    · right
      have distance : s.pc - 0x909c8 = (s.pc - 0x90a04) + (60 : Word) := by
        calc
          _ = (s.pc - 0x909c8 - (60 : Word)) + 60 := (BitVec.sub_add_cancel _ _).symm
          _ = _ := by rw [BitVec.sub_sub]; rfl
      unfold d
      rw [distance, BitVec.toNat_add]
      change 60 ≤ ((s.pc - 0x90a04).toNat + 60) % 2^64 ∧
        ((s.pc - 0x90a04).toNat + 60) % 2^64 < 72
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have divisible : d % 4 = 0 := by
    change s.pc.toNat % 4 = 0 at alignedPc
    unfold d
    bv_omega
  refine ⟨d / 4, ?_, ?_⟩
  · simp only [shapePrepIndices, List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · unfold shapePrepPc
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero divisible)]
    unfold d
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega

private theorem boundAlignedProcessStep {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {code : Code} {s t : LinuxProcess.Config OS}
    (binding : bindB img code = true)
    {i : Instr} {successors : List Word}
    (stepCode : code.instr s.cpu.integer.pc = some i)
    (branches : staticSuccs s.cpu.integer.pc .ordinary (.integer i) = some successors)
    (allAligned : ∀ p ∈ successors, aligned p 4)
    (one : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) s t) :
    ReplaceCtxRV64.stepOf code s.cpu.integer t.cpu.integer ∧ aligned t.cpu.integer.pc 4 := by
  obtain ⟨raw, fetch, decode, neSys⟩ := bind_sound binding stepCode
  have noSys : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [fetch]
    intro bad
    have eq : raw = 0x00000073 := (Prod.mk.inj (Option.some.inj bad)).2
    subst raw
    have ecall : RV64Mixed.decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) := by decide
    cases Option.some.inj (decode.symm.trans ecall)
    exact neSys rfl
  have hw := (LinuxProcess.hardware_projection noSys one).1
  have effect := RV64MixedBlock.execInteger_of_bound fetch decode hw
  have align := allAligned _ (execInteger_pc effect branches)
  refine ⟨?_, align⟩
  cases hw with
  | @exec raw' op fetched decoded live ok _ =>
    have same := Option.some.inj (fetched.symm.trans fetch)
    subst raw'
    have sameOp := Option.some.inj (decoded.symm.trans decode)
    subst op
    exact .exec live stepCode ok (fixedWidthEffect effect align)

theorem bound_aligned_process_run {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {code : Code} {D : Dom} {s t : LinuxProcess.Config OS}
    (binding : bindB img code = true)
    (covered : ∀ u, inDom D u → aligned u.pc 4 →
      ∃ i successors, code.instr u.pc = some i ∧
        staticSuccs u.pc .ordinary (.integer i) = some successors ∧
        ∀ p ∈ successors, aligned p 4)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom D c.cpu.integer) s t)
    (alignedPc : aligned s.cpu.integer.pc 4) :
    Core.Run (ReplaceCtxRV64.stepOf code) (inDom D) s.cpu.integer t.cpu.integer := by
  induction run with
  | done outside => exact .done outside
  | step inside one _ ih =>
    obtain ⟨i, successors, codeAt, branches, align⟩ := covered _ inside alignedPc
    obtain ⟨step, next⟩ := boundAlignedProcessStep binding codeAt branches align one
    exact .step inside step (ih next)

def alignedCodeRow (code : Code) (k : Nat) : Bool := Id.run do
  let pc := code.base + BitVec.ofNat 64 (4*k)
  let some i := code.instr pc | return false
  let some pcs := staticSuccs pc .ordinary (.integer i) | return false
  return pcs.all (fun p => decide (aligned p 4))

/-- Lift a statically covered contiguous replay interval to Linux by
checking each encoded successor's base-ISA alignment. -/
theorem contiguous_aligned_process_run {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {code : Code} {s t : LinuxProcess.Config OS} {n : Nat}
    (binding : bindB img code = true) (base : aligned code.base 4)
    (rows : (List.range n).all (alignedCodeRow code) = true)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom [(code.base, 4*n)] c.cpu.integer) s t)
    (alignedPc : aligned s.cpu.integer.pc 4) :
    Core.Run (ReplaceCtxRV64.stepOf code) (inDom [(code.base, 4*n)])
      s.cpu.integer t.cpu.integer := by
  apply bound_aligned_process_run binding _ run alignedPc
  intro u active alignedU
  let d := (u.pc - code.base).toNat
  have bound : d < 4*n := by
    simpa [Shared.Dom.mem, Shared.Region.mem, d] using active.1
  have multiple : d % 4 = 0 := by
    change code.base.toNat % 4 = 0 at base
    change u.pc.toNat % 4 = 0 at alignedU
    unfold d
    bv_omega
  have pc : u.pc = code.base + BitVec.ofNat 64 (4 * (d / 4)) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero multiple)]
    unfold d
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have row := List.all_eq_true.mp rows _ (List.mem_range.mpr (by omega : d / 4 < n))
  unfold alignedCodeRow at row
  simp only [Id.run] at row
  split at row
  · rename_i i instr
    split at row
    · rename_i pcs successors
      exact ⟨i, pcs, pc.symm ▸ instr, pc.symm ▸ successors,
        fun p hit => of_decide_eq_true (List.all_eq_true.mp row p hit)⟩
    · contradiction
  · contradiction

private theorem shapePrepCovered (s : State) (inside : inDom ShapeEnter.domain s)
    (alignedPc : aligned s.pc 4) :
    ∃ i successors, ShapeEnter.code.instr s.pc = some i ∧
      staticSuccs s.pc .ordinary (.integer i) = some successors ∧
      ∀ p ∈ successors, aligned p 4 := by
  obtain ⟨k, member, pc⟩ := shapePrepIndex inside alignedPc
  have h := List.all_eq_true.mp shapePrepChecked k member
  unfold shapePrepRow at h
  simp only [Id.run] at h
  split at h
  · rename_i i instruction
    split at h
    · rename_i successors branches
      exact ⟨i, successors, pc.symm ▸ instruction, pc.symm ▸ branches,
        fun p mem => of_decide_eq_true (List.all_eq_true.mp h p mem)⟩
    · contradiction
  · contradiction

/-- Project the actual prefix of GetTensorShape through the already checked
fixed-width replay. The two exit cutpoints both precede dynamic transfers. -/
theorem shape_prepare_process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909c8) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom ShapeEnter.domain c.cpu.integer) s t) :
    ShapePrep s.cpu.integer t.cpu.integer := by
  have binding : bindB img ShapeEnter.code = true := by
    rcases image with rfl | rfl
    · exact shapeEnter_bound.1
    · exact shapeEnter_bound.2
  have base := bound_aligned_process_run binding shapePrepCovered run (by rw [pc]; decide)
  obtain ⟨_, counted⟩ := Core.Run.toN base
  obtain ⟨u, _, post, _, _, tail⟩ := shape_prepare pc live link counted
  have outside : ¬ inDom ShapeEnter.domain u := by
    intro inside
    rcases post.next with empty | copy
    · have bad := inside.1
      rw [empty.1] at bad
      exact (by decide : ¬ ShapeEnter.domain.mem 0x90a10) bad
    · have bad := inside.1
      rw [copy.pc] at bad
      exact (by decide : ¬ ShapeEnter.domain.mem 0x909f4) bad
  cases tail with
  | done => exact post
  | step active _ _ => exact (outside active).elim

structure ShapeMemcpyEntry (s t : State) : Prop where
  pc : t.pc = 0xc9a28
  live : t.exit = none
  sp : t.reg 2 = s.reg 2 - 16
  dst : t.reg 10 = s.reg 10 + 4
  src : t.reg 11 = shapeDimsPointer s + 4
  bytes : t.reg 12 = shapeBytes s
  link : t.reg 1 = 0x909f8
  savedLink : (∀ i < 8, 4 ≤ (s.reg 2 - 8 + BitVec.ofNat 64 i - s.reg 10).toNat) →
    loadVal .ld t.mem (s.reg 2 - 8) = s.reg 1
  mem : ∀ x, 16 ≤ (x - (s.reg 2 - 16)).toNat →
    4 ≤ (x - s.reg 10).toNat → t.mem x = s.mem x

set_option maxHeartbeats 500000 in
theorem shape_enter_memcpy {img : RV64Mixed.Image} {P : Perm}
    {s : State} {a t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (facts : ShapeBeforeMemcpy s a.integer)
    (frame : ∀ x, 16 ≤ (x - (s.reg 2 - 16)).toNat →
      4 ≤ (x - s.reg 10).toNat → a.integer.mem x = s.mem x)
    (step : RV64Mixed.Step img P a t) : ShapeMemcpyEntry s t.integer := by
  have checked : ReplaceMixed.bindB img ShapeEnter.code = true := by
    rcases image with rfl | rfl
    · exact shapeEnter_bound.1
    · exact shapeEnter_bound.2
  obtain ⟨raw, fetched, decoded, _⟩ := ReplaceMixed.bind_sound checked
    (pc := 0x909f4) (i := .jalr 1 1 56) (by decide +kernel)
  have fetched' : img.fetch a.integer.pc = some (.ordinary, raw) := facts.pc ▸ fetched
  cases step with
  | @exec code op read decoder _ _ effect =>
    have rawEq := Option.some.inj (read.symm.trans fetched')
    subst code
    have opEq := Option.some.inj (decoder.symm.trans decoded)
    subst op
    have call : RV64Mixed.exec .ordinary (.integer (.jalr 1 1 56)) a =
        some { a with integer := (a.integer.setReg 1 0x909f8).setPc 0xc9a28 } := by
      simp only [RV64Mixed.exec, RV64Mixed.execInteger, facts.pc]
      rw [facts.targetBase]
      rfl
    have same := Option.some.inj (effect.symm.trans call)
    subst t
    have other (r : Reg) (ne : r ≠ 1) :
        ((a.integer.setReg 1 0x909f8).setPc 0xc9a28).reg r = a.integer.reg r := by
      unfold State.reg State.setReg State.setPc State.upd
      simp [ne]
    exact ⟨rfl, facts.live, (other 2 (by decide)).trans facts.sp,
      (other 10 (by decide)).trans facts.dst, (other 11 (by decide)).trans facts.src,
      (other 12 (by decide)).trans facts.bytes,
      by rw [State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)], facts.savedLink, frame⟩

set_option maxHeartbeats 100000 in
/-- Read the copy length from the input tensor when the saved return
address is disjoint from the tensor and dimension headers. -/
theorem ShapeMemcpyEntry.length_of_dims {s t : State} {dims : Word} {count : Word}
    (prepared : ShapeMemcpyEntry s t)
    (pointer : loadVal .ld s.mem (s.reg 11 + 8) = dims)
    (length : loadVal .lw s.mem dims = count)
    (pointerOutside : ∀ i < 8, 8 ≤ (s.reg 11 + 8 + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat)
    (lengthOutside : ∀ i < 4, 8 ≤ (dims + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat) :
    t.reg 12 = 4 * count := by
  have pointerFrame : loadVal .ld (shapeSavedMem s) (s.reg 11 + 8) =
      loadVal .ld s.mem (s.reg 11 + 8) :=
    loadVal_congr .ld (readLE_writeLE_out _ _ _ _ pointerOutside)
  have ptrSaved : shapeDimsPointer s = dims := pointerFrame.trans pointer
  have countFrame : loadVal .lw (shapeSavedMem s) dims = loadVal .lw s.mem dims :=
    loadVal_congr .lw (readLE_writeLE_out _ _ _ _ lengthOutside)
  calc
    t.reg 12 = shapeBytes s := prepared.bytes
    _ = 4 * loadVal .lw (shapeSavedMem s) (shapeDimsPointer s) := rfl
    _ = 4 * count := by rw [ptrSaved, countFrame, length]

theorem shape_restore {s : State} (pc : s.pc = 0x909f8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix ShapeRestore.code ShapeRestore.domain s (fun t =>
      t.pc = 0x90a00 ∧ t.exit = none ∧ t.reg 2 = s.reg 2 + 16 ∧ t.mem = s.mem ∧
      t.reg 1 = loadVal .ld s.mem (s.reg 2 + 8)) := by
  have shape : (outs ShapeRestore.code ShapeRestore.domain ShapeRestore.cuts ShapeRestore.fuel
      ShapeRestore.entry ShapeRestore.tree).all (fun o =>
      o.1.pc == some 0x90a00 && Gen.get o.1 2 == addr 2 16 &&
      o.1.mem == .mvar 0 && Gen.get o.1 1 == .ld .ld (.mvar 0) (addr 2 8)) = true := by decide +kernel
  refine fun _ _ run => consume (c := ShapeRestore.code) (D := ShapeRestore.domain)
    (cuts := ShapeRestore.cuts) (fuel := ShapeRestore.fuel) (tree := ShapeRestore.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have h := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨pc', sp⟩, mem⟩, ra⟩ := h
  have saved := rep.2.2.2.2.1
  rw [mem] at saved
  exact ⟨pc_of_output rep pc', rep.2.1, reg_of rep 2 sp, saved, reg_of rep 1 ra⟩

private theorem read_of_output {c : Code} {o : Side × Path} {s t : State}
    (rep : Rep (mach c) 1 (Gen.entryEnv (M := mach c) s) o.1 t)
    (r : Reg) {value : Tm} (computed : nf (.ld .ld o.1.mem (.var r.val)) = value) :
    read64 t.mem (s.reg r) = value.W (Gen.entryEnv (M := mach c) s) := by
  have h := congrArg V.W (nf_eval (Gen.entryEnv (M := mach c) s) (.ld .ld o.1.mem (.var r.val)))
  rw [computed] at h
  have words : (Gen.entryEnv (M := mach c) s).w r.val = s.reg r := by
    change Gen.regN (M := mach c) s r.val = s.reg r
    simp only [Gen.regN, r.isLt, ite_true]
    change NoCompiler.Rel.regN s r.val = s.reg r
    simp only [NoCompiler.Rel.regN, r.isLt, dite_true]
  change value.W (Gen.entryEnv (M := mach c) s) =
    read64 (o.1.mem.M (Gen.entryEnv (M := mach c) s)) ((Gen.entryEnv (M := mach c) s).w r.val) at h
  have memory : t.mem = o.1.mem.M (Gen.entryEnv (M := mach c) s) := rep.2.2.2.2.1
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
  bindF (fetchG Person.Orig.getL 0x8341c) stub.code && unpatched stub.code &&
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
  have hlo : bindB Person.Orig.imgL stub.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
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
  exact congrArg (BitVec.ofNat 64) (Shared.readLE_congr frame)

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
      apply Shared.writeLE_other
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
    exact Shared.writeLE_other _ _ _ _ _ (by change 8 ≤ (x - s.reg 10).toNat; omega)

theorem store_callback {s : State} (pc : s.pc = 0x9095c) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) (fn : s.reg 13 = 0x8b8f4) :
    Prefix StoreCallback.code StoreCallback.domain s (fun t =>
      t.pc = 0x90978 ∧ t.exit = none ∧ t.reg 1 = s.reg 1 ∧ Registered t.mem (s.reg 10)) := by
  intro n t run
  obtain ⟨u, m, ⟨entry, done, ra, registered, _, _⟩, steps, progress, rest⟩ :=
    store_callback_effect pc live link fn run
  exact ⟨u, m, ⟨entry, done, ra, registered⟩, steps, progress, rest⟩

theorem dispatcher_link_words :
    Person.Orig.imgL.fetch 0x89f40 = some (.ordinary, 0x000600e7) ∧
    Person.ConvHot.imgR.fetch 0x89f40 = some (.ordinary, 0x000600e7) := by
  have old : Person.Orig.imgL.fetch 0x89f40 = some (.ordinary, 0x000600e7) := by
    rw [Person.Orig.fetchL]
    decide +kernel
  exact ⟨old, (Person.ConvHot.hfetch _ (by decide +kernel) (by decide +kernel)).symm.trans old⟩

/-- Any genuine graph-dispatcher call establishes the same link. Its target
does not participate in computing that link or changing s0. -/
theorem dispatcher_link_step {img : RV64Mixed.Image} {s t : RV64Mixed.State} {P : Perm}
    (fetch : img.fetch 0x89f40 = some (.ordinary, 0x000600e7))
    (pc : s.integer.pc = 0x89f40) (step : RV64Mixed.Step img P s t) :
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
    have align : aligned target 2 := RV64.Lower.Mixed.aligned_and_not1 _
    have execCall : RV64Mixed.exec .ordinary (.integer (.jalr 1 12 0)) s =
        some {s with integer := (s.integer.setReg 1 0x89f44).setPc target} := by
      simp only [RV64Mixed.exec, RV64Mixed.execInteger, pc]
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
