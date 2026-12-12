import Person.Program.Caller.Plans
import Person.Program.Caller.Evidence
import NoCompiler.Core.ReplaySummary
import NoCompiler.Deployment.Linux.Observable
import NoCompiler.ISA.RV64.Rel.MixedBlock
open NoCompiler.ISA.RV64.Rel

/-! # ConvEval's checked code blocks and helper calls

The ConvEval blocks bound in both images (`bound`: unpatched, the words at their pcs), the helper
calls' entries (`helper_entry`), the quantized parameters' setup, padding and restore, and the
shape copy's preparation and `memcpy` entry (`shape_prepare`, `ShapeMemcpyEntry`). -/

namespace Person.Program.Caller.Provenance
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Program.Caller.Plans
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def unpatched (c : Code) : Bool :=
  (List.range c.words.size).all fun i =>
    let p := c.base + BitVec.ofNat 64 (4 * i)
    decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)

theorem bindFinal {c : Code}
    (orig : bindB Person.Program.Original.imgL c = true) (same : unpatched c = true) :
    bindB Person.ConvHot.imgR c = true := by
  rw [bindB_eq] at orig ⊢
  rw [bindF_congr (g := Person.Program.Original.imgL.fetch) (fun i hi => ?_), orig]
  have h := of_decide_eq_true (List.all_eq_true.mp same i (List.mem_range.mpr hi))
  exact (Person.ConvHot.hfetch _ h.1 h.2).symm

def bound (code : Code) : Prop :=
  bindB Person.Program.Original.imgL code = true ∧ bindB Person.ConvHot.imgR code = true

theorem convSave_bound : bound ConvSave.code := by
  have h : bindB Person.Program.Original.imgL ConvSave.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem convRestore_bound : bound ConvRestore.code := by
  have h : bindB Person.Program.Original.imgL ConvRestore.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem selectRegistration_bound : bound SelectRegistration.code := by
  have h : bindB Person.Program.Original.imgL SelectRegistration.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem dispatcherCallback_bound : bound DispatcherCallback.code := by
  have h : bindB Person.Program.Original.imgL DispatcherCallback.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem registerConv_bound : bound RegisterConv.code := by
  have h : bindB Person.Program.Original.imgL RegisterConv.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem storeCallback_bound : bound StoreCallback.code := by
  have h : bindB Person.Program.Original.imgL StoreCallback.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem convCallSetup_bound : bound ConvCallSetup.code := by
  have h : bindB Person.Program.Original.imgL ConvCallSetup.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem quantizedSetup_bound : bound QuantizedSetup.code := by
  have h : bindB Person.Program.Original.imgL QuantizedSetup.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem runtimePadding_bound : bound RuntimePadding.code := by
  have h : bindB Person.Program.Original.imgL RuntimePadding.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem quantizedRestore_bound : bound QuantizedRestore.code := by
  have h : bindB Person.Program.Original.imgL QuantizedRestore.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem shapeEnter_bound : bound ShapeEnter.code := by
  have h : bindB Person.Program.Original.imgL ShapeEnter.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem shapeRestore_bound : bound ShapeRestore.code := by
  have h : bindB Person.Program.Original.imgL ShapeRestore.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem contextCtor_bound : bound ContextCtor.code := by
  have h : bindB Person.Program.Original.imgL ContextCtor.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem contextInit_bound : bound ContextInit.code := by
  have h : bindB Person.Program.Original.imgL ContextInit.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

abbrev Prefix (code : Code) (domain : Dom) :=
  Core.ReplayPrefixOn (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) (inDom domain)

def outs (c : Code) (D : Dom) (cuts : List (Word × Nat)) (fuel : Nat)
    (entry : Word) (tree : Replay) : List (Side × Path) :=
  (play c D cuts fuel entry [] tree).getD []

theorem consume {c : Code} {D : Dom} {cuts : List (Word × Nat)} {fuel : Nat}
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

theorem reg_of {c : Code} {o : Side × Path} {s t : State}
    (rep : Rep (mach c) 1 (Gen.entryEnv (M := mach c) s) o.1 t)
    (r : Reg) {value : Tm} (eq : Gen.get o.1 r.val = value) :
    t.reg r = value.W (Gen.entryEnv (M := mach c) s) := by
  have h := rep.2.2.1 _ r.isLt
  rw [eq] at h
  change NoCompiler.Rel.regN t r.val = _ at h
  simpa only [NoCompiler.Rel.regN, r.isLt, dite_true] using h

def addr (reg : Nat) (off : Word) : Tm := .rop .add (.var reg) (.lit off)
def ld (reg : Nat) (off : Word) : Tm := .ld .ld (.mvar 0) (addr reg off)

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
  bindF (fetchG Person.Program.Original.getL 0x8341c) call.code && unpatched call.code &&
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
  have hlo : bindB Person.Program.Original.imgL call.code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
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
    (run : NoCompiler.ISA.RV64.Mixed.execInteger .ordinary i s = some t)
    (a : aligned t.pc 4) : NoCompiler.exec i s = some t := by
  cases i <;> simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.Mixed.Width.bytes, NoCompiler.exec,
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
    simpa [inDom, Machine.Dom.mem, Machine.Region.mem, ShapeEnter.domain, d] using inside.1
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

private theorem boundAlignedProcessStep {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {code : Code} {s t : NoCompiler.Deployment.Linux.Config OS}
    (binding : bindB img code = true)
    {i : Instr} {successors : List Word}
    (stepCode : code.instr s.cpu.integer.pc = some i)
    (branches : staticSuccs s.cpu.integer.pc .ordinary (.integer i) = some successors)
    (allAligned : ∀ p ∈ successors, aligned p 4)
    (one : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code s.cpu.integer t.cpu.integer ∧ aligned t.cpu.integer.pc 4 := by
  obtain ⟨raw, fetch, decode, neSys⟩ := bind_sound binding stepCode
  have noSys : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [fetch]
    intro bad
    have eq : raw = 0x00000073 := (Prod.mk.inj (Option.some.inj bad)).2
    subst raw
    have ecall : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) := by decide
    cases Option.some.inj (decode.symm.trans ecall)
    exact neSys rfl
  have hw := (NoCompiler.Deployment.Linux.hardware_projection noSys one).1
  have effect := NoCompiler.ISA.RV64.Rel.MixedBlock.execInteger_of_bound fetch decode hw
  have align := allAligned _ (execInteger_pc effect branches)
  refine ⟨?_, align⟩
  cases hw with
  | @exec raw' op fetched decoded live ok _ =>
    have same := Option.some.inj (fetched.symm.trans fetch)
    subst raw'
    have sameOp := Option.some.inj (decoded.symm.trans decode)
    subst op
    exact .exec live stepCode ok (fixedWidthEffect effect align)

theorem bound_aligned_process_run {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {code : Code} {D : Dom} {s t : NoCompiler.Deployment.Linux.Config OS}
    (binding : bindB img code = true)
    (covered : ∀ u, inDom D u → aligned u.pc 4 →
      ∃ i successors, code.instr u.pc = some i ∧
        staticSuccs u.pc .ordinary (.integer i) = some successors ∧
        ∀ p ∈ successors, aligned p 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom D c.cpu.integer) s t)
    (alignedPc : aligned s.cpu.integer.pc 4) :
    Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom D) s.cpu.integer t.cpu.integer := by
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
theorem contiguous_aligned_process_run {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {code : Code} {s t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (binding : bindB img code = true) (base : aligned code.base 4)
    (rows : (List.range n).all (alignedCodeRow code) = true)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom [(code.base, 4*n)] c.cpu.integer) s t)
    (alignedPc : aligned s.cpu.integer.pc 4) :
    Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom [(code.base, 4*n)])
      s.cpu.integer t.cpu.integer := by
  apply bound_aligned_process_run binding _ run alignedPc
  intro u active alignedU
  let d := (u.pc - code.base).toNat
  have bound : d < 4*n := by
    simpa [Machine.Dom.mem, Machine.Region.mem, d] using active.1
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
theorem shape_prepare_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909c8) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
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
theorem shape_enter_memcpy {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s : State} {a t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (facts : ShapeBeforeMemcpy s a.integer)
    (frame : ∀ x, 16 ≤ (x - (s.reg 2 - 16)).toNat →
      4 ≤ (x - s.reg 10).toNat → a.integer.mem x = s.mem x)
    (step : NoCompiler.ISA.RV64.Mixed.Step img P a t) : ShapeMemcpyEntry s t.integer := by
  have checked : NoCompiler.Deployment.RV64.bindB img ShapeEnter.code = true := by
    rcases image with rfl | rfl
    · exact shapeEnter_bound.1
    · exact shapeEnter_bound.2
  obtain ⟨raw, fetched, decoded, _⟩ := NoCompiler.Deployment.RV64.bind_sound checked
    (pc := 0x909f4) (i := .jalr 1 1 56) (by decide +kernel)
  have fetched' : img.fetch a.integer.pc = some (.ordinary, raw) := facts.pc ▸ fetched
  cases step with
  | @exec code op read decoder _ _ effect =>
    have rawEq := Option.some.inj (read.symm.trans fetched')
    subst code
    have opEq := Option.some.inj (decoder.symm.trans decoded)
    subst op
    have call : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer (.jalr 1 1 56)) a =
        some { a with integer := (a.integer.setReg 1 0x909f8).setPc 0xc9a28 } := by
      simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, facts.pc]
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

theorem read_of_output {c : Code} {o : Side × Path} {s t : State}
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

end Person.Program.Caller.Provenance
