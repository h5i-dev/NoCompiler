import Person.Program.Replacement.HotImage
import Person.Program.Runtime.MemcpyWordcopy

namespace Person.Program.Tensor.Shape

open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.ReplaceMixedElf
open NoCompiler.Deployment
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.RV64MixedBlock

set_option maxRecDepth 12000
set_option maxHeartbeats 400000

private noncomputable def fileL (i : Nat) : Option UInt8 :=
  if i < Person.Orig.origSize then getP 17 Person.Orig.origTree i else none

private noncomputable def fileR (i : Nat) : Option UInt8 :=
  if 0x238 ≤ i ∧ i < 0x238 + 56 then Person.ConvHot.phdrBytes[i - 0x238]? else fileL i

private def imageMem (elf : Elf) (file : Nat → Option UInt8) (a : Word) : NoCompiler.Byte :=
  match elf.segmentAt a with
  | none => 0
  | some seg =>
    let lead := seg.address % elf.page.size
    let offset := seg.fileOffset - lead + (a.toNat - seg.pageStart elf.page)
    if seg.fileSize != 0 && (seg.fileSize == seg.memorySize || offset < seg.fileOffset + seg.fileSize)
    then BitVec.ofNat 8 ((file offset).getD 0).toNat
    else 0

private theorem imageMemL (a : Word) : (Person.Orig.elfL.byte a).getD 0 =
    imageMem Person.Orig.elfL fileL a := by
  have file (i : Nat) : Person.Orig.elfL.bytes.data[i]? = fileL i := treeBytes_get _ _ _ _
  unfold Elf.byte imageMem
  simp only [file]
  split <;> simp_all <;> split <;> simp_all

private theorem imageMemR (a : Word) : (Person.ConvHot.elfP.byte a).getD 0 =
    imageMem Person.ConvHot.elfP fileR a := by
  have file (i : Nat) : Person.ConvHot.elfP.bytes.data[i]? = fileR i := by
    rw [Person.ConvHot.getP0]
    unfold fileR
    split
    · rfl
    · exact treeBytes_get _ _ _ _
  unfold Elf.byte imageMem
  simp only [file]
  split <;> simp_all <;> split <;> simp_all

/-- The runtime replaces a FlatBuffers offset with its absolute address. -/
def offset32 (mem : Mem) (p : Word) : Word := p + loadVal .lwu mem p

def field16 (mem : Mem) (table : Word) (field : Word) : Word :=
  loadVal .lhu mem (table - loadVal .lw mem table + field)

def tensors (mem : Mem) : Word :=
  let model := offset32 mem 0x16e50
  let graphs := offset32 mem (model + field16 mem model 8)
  let graph := offset32 mem (graphs + 4)
  offset32 mem (graph + field16 mem graph 4)

def tensorAt (mem : Mem) (k : Nat) : Word :=
  offset32 mem (tensors mem + 4 + BitVec.ofNat 64 (4*k))

/-- The allocator directly uses this immutable vector when the model has
a shape field, and otherwise supplies an address of an empty shape. -/
def shapeAt (mem : Mem) (t : Word) : Word :=
  let off := field16 mem t 4
  if field16 mem t 0 < 5 ∨ off = 0 then 0x60b60 else offset32 mem (t + off)

private def valid (m : Mem) : Bool :=
  loadVal .lwu m (tensors m) == 89 &&
    (List.range 89).all fun k =>
      let p := shapeAt m (tensorAt m k)
      decide (0x10000 ≤ p.toNat ∧ p.toNat + 4 ≤ 0x8241c ∧ (loadVal .lw m p).toNat ≤ 4)

private theorem checkedL : valid (imageMem Person.Orig.elfL fileL) = true := by decide +kernel
private theorem checkedR : valid (imageMem Person.ConvHot.elfP fileR) = true := by decide +kernel

theorem ranked {m : Mem}
    (image : m = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      m = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    {k : Nat} (index : k < 89) :
    let d := shapeAt m (tensorAt m k)
    0x10000 ≤ d.toNat ∧ d.toNat + 4 ≤ 0x8241c ∧ (loadVal .lw m d).toNat ≤ 4 := by
  have checked : valid m = true := by
    rcases image with rfl | rfl
    · rw [funext imageMemL]; exact checkedL
    · rw [funext imageMemR]; exact checkedR
  simp only [valid, Bool.and_eq_true] at checked
  exact of_decide_eq_true (List.all_eq_true.mp checked.2 _ (List.mem_range.mpr index))

/-- The type byte read by the allocator, with the FlatBuffers default. -/
def tensorType (m : Mem) (tensor : Word) : Word :=
  let off := field16 m tensor 6
  if field16 m tensor 0 < 7 ∨ off = 0 then 0 else loadVal .lbu m (tensor + off)

private def typesOk (m : Mem) : Bool :=
  (List.range 89).all fun k =>
    let typ := tensorType m (tensorAt m k)
    decide (typ = 2 ∨ typ = 9)

private theorem typesL : typesOk (imageMem Person.Orig.elfL fileL) = true := by decide +kernel
private theorem typesR : typesOk (imageMem Person.ConvHot.elfP fileR) = true := by decide +kernel

/-- The actual model uses only the two checked conversion paths, int32 and int8. -/
theorem type_of_model {m : Mem}
    (image : m = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      m = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    {k : Nat} (index : k < 89) :
    tensorType m (tensorAt m k) = 2 ∨ tensorType m (tensorAt m k) = 9 := by
  have checked : typesOk m = true := by
    rcases image with rfl | rfl
    · rw [funext imageMemL]; exact typesL
    · rw [funext imageMemR]; exact typesR
  exact of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr index))

private def shapeReads (m : Mem) (t : Word) : List (Word × Nat) :=
  let vtable := t - loadVal .lw m t
  [(t, 4), (vtable, 2), (vtable + 4, 2), (t + field16 m t 4, 4),
    (vtable + 6, 2), (t + field16 m t 6, 1)]

private def safeReads (m : Mem) : Bool :=
  (List.range 89).all fun k =>
    (shapeReads m (tensorAt m k)).all fun (a, n) =>
      decide (0x10000 ≤ a.toNat ∧ a.toNat + n ≤ 0x8241c)

private theorem checkedReadsL : safeReads (imageMem Person.Orig.elfL fileL) = true := by decide +kernel
private theorem checkedReadsR : safeReads (imageMem Person.ConvHot.elfP fileR) = true := by decide +kernel

/-- The actual pointer decoder may read runtime memory, since the
certificate bounds each byte used by the descriptor lookup in readonly
ELF pages. This lifts the static tensor shape fact to a live mapping. -/
theorem shape_at_live {image : Mem} {runtime : Mem} {k : Nat}
    (boundImage : image = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      image = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (index : k < 89)
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c → runtime a = image a) :
    shapeAt runtime (tensorAt image k) = shapeAt image (tensorAt image k) := by
  let t := tensorAt image k
  let v := t - loadVal .lw image t
  have scan : safeReads image = true := by
    rcases boundImage with rfl | rfl
    · rw [funext imageMemL]; exact checkedReadsL
    · rw [funext imageMemR]; exact checkedReadsR
  have certified := List.all_eq_true.mp scan k (List.mem_range.mpr index)
  have equal {a : Word} {n : Nat} (atRead : (a, n) ∈ shapeReads image t) :
      readLE runtime a n = readLE image a n := by
    have bounds : 0x10000 ≤ a.toNat ∧ a.toNat + n ≤ 0x8241c :=
      of_decide_eq_true (List.all_eq_true.mp certified _ atRead)
    apply readLE_congr
    intro i hi
    have index : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have add : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, index, Nat.mod_eq_of_lt (by omega)]
    exact readonly _ (by rw [add]; omega) (by rw [add]; omega)
  have vt : loadVal .lw runtime t = loadVal .lw image t :=
    loadVal_congr .lw (equal (by simp [shapeReads, LdOp.width]))
  have len : field16 runtime t 0 = field16 image t 0 := by
    unfold field16
    rw [vt]
    have zero : t - loadVal .lw image t + (0 : Word) = v := BitVec.add_zero _
    rw [zero]
    exact loadVal_congr .lhu (equal (by simp [shapeReads, v, LdOp.width]))
  have slot : field16 runtime t 4 = field16 image t 4 := by
    unfold field16
    rw [vt]
    exact loadVal_congr .lhu (equal (by simp [shapeReads, LdOp.width]))
  have pointer : offset32 runtime (t + field16 image t 4) =
      offset32 image (t + field16 image t 4) := by
    unfold offset32
    rw [loadVal_congr .lwu (equal (by simp [shapeReads, LdOp.width]))]
  change shapeAt runtime t = shapeAt image t
  unfold shapeAt
  dsimp only
  rw [len, slot, pointer]

/-- Type conversion in the live allocator reads the original model's type
byte from the same immutable descriptor as its shape. -/
theorem tensor_type_at_live {image runtime : Mem} {k : Nat}
    (boundImage : image = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      image = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (index : k < 89)
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c → runtime a = image a) :
    tensorType runtime (tensorAt image k) = tensorType image (tensorAt image k) := by
  let t := tensorAt image k
  let v := t - loadVal .lw image t
  have scan : safeReads image = true := by
    rcases boundImage with rfl | rfl
    · rw [funext imageMemL]; exact checkedReadsL
    · rw [funext imageMemR]; exact checkedReadsR
  have certified := List.all_eq_true.mp scan k (List.mem_range.mpr index)
  have equal {a : Word} (op : LdOp) (atRead : (a, op.width) ∈ shapeReads image t) :
      loadVal op runtime a = loadVal op image a := by
    have bounds : 0x10000 ≤ a.toNat ∧ a.toNat + op.width ≤ 0x8241c :=
      of_decide_eq_true (List.all_eq_true.mp certified _ atRead)
    apply loadVal_congr
    apply readLE_congr
    intro i hi
    have offset : (BitVec.ofNat 64 i).toNat = i :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have add : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, offset, Nat.mod_eq_of_lt (by omega)]
    exact readonly _ (by rw [add]; omega) (by rw [add]; omega)
  have vt : loadVal .lw runtime t = loadVal .lw image t :=
    equal .lw (by simp [shapeReads, LdOp.width])
  have len : field16 runtime t 0 = field16 image t 0 := by
    unfold field16
    rw [vt, show v + (0 : Word) = v from BitVec.add_zero _]
    exact equal .lhu (by simp [shapeReads, v, LdOp.width])
  have slot : field16 runtime t 6 = field16 image t 6 := by
    unfold field16
    rw [vt]
    exact equal .lhu (by simp [shapeReads, LdOp.width])
  change tensorType runtime t = tensorType image t
  unfold tensorType
  dsimp only
  rw [len, slot, equal .lbu (by simp [shapeReads, LdOp.width])]

#print axioms tensor_type_at_live

#print axioms shape_at_live

/-- A runtime tensor pointing into either checked model has a bounded copy
length, provided its dimension header remains byte-for-byte intact. -/
theorem length_of_model_shape {image : Mem} {s t : State} {k offset : Nat}
    (boundImage : image = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      image = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (index : k < 89) (size : offset ≤ 192)
    (prepared : Person.Program.Caller.Provenance.ShapeMemcpyEntry s t)
    (pointer : loadVal .ld s.mem (s.reg 11 + 8) = shapeAt image (tensorAt image k))
    (rankBytes : ∀ i < 4,
      s.mem (shapeAt image (tensorAt image k) + BitVec.ofNat 64 i) =
        image (shapeAt image (tensorAt image k) + BitVec.ofNat 64 i))
    (ptrFrame : ∀ i < 8,
      8 ≤ (s.reg 11 + 8 + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat)
    (rankFrame : ∀ i < 4,
      8 ≤ (shapeAt image (tensorAt image k) + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat) :
    offset + 4 + (t.reg 12).toNat ≤ 304 := by
  have exactRank : loadVal .lw s.mem (shapeAt image (tensorAt image k)) =
      loadVal .lw image (shapeAt image (tensorAt image k)) :=
    loadVal_congr .lw (readLE_congr rankBytes)
  exact Person.Program.Runtime.MemcpyWordcopy.shape_length_fits prepared pointer exactRank ptrFrame rankFrame
    (Nat.le_trans (ranked boundImage index).2.2 (by decide)) size

private theorem bound_instruction {img : RV64Mixed.Image} {pc : Word} {raw : BitVec 32}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (source : Person.Orig.imgL.fetch pc = some (.ordinary, raw))
    (conv : ¬ Person.ConvHot.Dc.mem pc) (requant : ¬ Person.ConvHot.Dq.mem pc) :
    img.fetch pc = some (.ordinary, raw) := by
  rcases image with rfl | rfl
  · exact source
  · exact (Person.ConvHot.hfetch _ conv requant).symm.trans source

/-- The allocator stores the selected dims pointer in the exact linked
TfLiteEvalTensor field. The other tensor fields and previously allocated
objects are subject to the eight-byte frame. -/
theorem publish_dims {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x8748c)
    (edge : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) s t) :
    t.cpu.integer.pc = 0x87490 ∧
      loadVal .ld t.cpu.integer.mem (s.cpu.integer.reg 21 - 8) = s.cpu.integer.reg 10 ∧
      (∀ x, 8 ≤ (x - (s.cpu.integer.reg 21 - 8)).toNat →
        t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  have fetched : img.fetch s.cpu.integer.pc = some (.ordinary, 0xfeaabc23) := by
    rw [pc]
    exact bound_instruction image (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
  have safe : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [fetched]
    decide
  have hardware := (LinuxProcess.hardware_projection safe edge).1
  have effects := execInteger_of_bound fetched
    (show RV64Mixed.decodeFetched (.ordinary, 0xfeaabc23) =
      some (.integer (.store .sd 21 10 (-8))) by decide) hardware
  simp only [RV64Mixed.execInteger, NoCompiler.exec] at effects
  split at effects
  · have out := (Option.some.inj effects).symm
    have storeAt : ea s.cpu.integer 21 (-8) = s.cpu.integer.reg 21 - 8 := by
      unfold ea
      rw [BitVec.sub_eq_add_neg]
      rfl
    have mem : t.cpu.integer.mem = writeLE s.cpu.integer.mem (s.cpu.integer.reg 21 - 8)
        (s.cpu.integer.reg 10).toNat 8 := by
      rw [out, State.setPc_mem, State.setPc_mem, State.setMem_mem, storeAt]
      rfl
    refine ⟨by rw [out, State.setPc_pc, pc]; rfl, ?_, ?_⟩
    · unfold NoCompiler.loadVal NoCompiler.read64
      rw [mem]
      have read := readLE_writeLE_in s.cpu.integer.mem (s.cpu.integer.reg 21 - 8)
        (s.cpu.integer.reg 10).toNat (by decide : 0 + 8 ≤ 8) (by decide)
      have address : s.cpu.integer.reg 21 - 8 + BitVec.ofNat 64 0 =
          s.cpu.integer.reg 21 - 8 := BitVec.add_zero _
      rw [address] at read
      rw [read]
      simp only [Nat.pow_zero, Nat.div_one]
      rw [show (256 : Nat)^8 = 2^64 by decide, Nat.mod_eq_of_lt (s.cpu.integer.reg 10).isLt,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · intro x outside
      rw [mem]
      exact writeLE_other _ _ _ _ _ outside
  · cases effects

private def tensorLookup : List Row := [
  ⟨0x896e0, (.ordinary, 0x03853503)⟩, ⟨0x896e4, (.ordinary, 0x02852603)⟩,
  ⟨0x896e8, (.ordinary, 0x02053503)⟩, ⟨0x896ec, (.ordinary, 0x00461613)⟩,
  ⟨0x896f0, (.ordinary, 0x00c50533)⟩, ⟨0x896f4, (.ordinary, 0x00853503)⟩,
  ⟨0x896f8, (.ordinary, 0x20b5a5b3)⟩, ⟨0x896fc, (.ordinary, 0x20a5e533)⟩]

def lookupContext (s : State) : Word := loadVal .ld s.mem (s.reg 10 + 56)

def lookupTensorBase (s : State) : Word :=
  let graph := lookupContext s
  let allocations := loadVal .ld s.mem (graph + 32)
  let index := loadVal .lw s.mem (graph + 40)
  loadVal .ld s.mem (16 * index + allocations + 8)

private def lookupTerm : Tm :=
  let add := Tm.rop .add
  let mul := Tm.rop .mul
  let ld := fun a => Tm.ld .ld (.mvar 0) a
  let graph := ld (add (.var 10) (.lit 56))
  let alloc := ld (add graph (.lit 32))
  let index := Tm.ld .lw (.mvar 0) (add graph (.lit 40))
  add (mul (.lit 24) (.var 11)) (ld (add (add (mul (.lit 16) index) alloc) (.lit 8)))

private theorem tensorLookupBound {img : RV64Mixed.Image}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) :
    checked img.fetch 0x89700 tensorLookup = true := by
  have source : checked Person.Orig.imgL.fetch 0x89700 tensorLookup = true := by
    rw [Person.Orig.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact source
  · rw [checked_congr (g := Person.Orig.imgL.fetch), source]
    intro row member
    have all : tensorLookup.all (fun r =>
      decide (¬ Person.ConvHot.Dc.mem r.pc ∧ ¬ Person.ConvHot.Dq.mem r.pc)) = true := by decide
    have outside := of_decide_eq_true (List.all_eq_true.mp all row member)
    exact (Person.ConvHot.hfetch _ outside.1 outside.2).symm

/-- The exact runtime lookup in the checked context vtable uses the
16-byte subgraph descriptor and 24-byte eval tensor records. -/
theorem eval_tensor_lookup_effect {img : RV64Mixed.Image} {P : NoCompiler.Perm}
    {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0x896e0) (live : s.integer.exit = none)
    (run : Core.Run (RV64Mixed.Step img P) (fun u => u.integer.pc ∈ tensorLookup.map Row.pc) s t) :
    t.integer.pc = 0x89700 ∧ t.integer.reg 10 = 24 * s.integer.reg 11 + lookupTensorBase s.integer ∧
      t.integer.mem = s.integer.mem ∧ t.integer.reg 1 = s.integer.reg 1 ∧
      t.integer.reg 2 = s.integer.reg 2 ∧ t.integer.exit = none := by
  let post := fun side => Gen.get side 10 == lookupTerm && side.mem == .mvar 0 &&
    Gen.get side 1 == .var 63 && Gen.get side 2 == .var 2
  have plan : confirms tensorLookup 200 (first tensorLookup 0x89700) post = true := by decide +kernel
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨mid, _, side, ended, facts, rep, tail⟩ :=
    replay (tensorLookupBound image) pc live (fun _ h => h) plan counted
  have outside : ¬ mid.integer.pc ∈ List.map Row.pc tensorLookup := by
    rw [ended]
    decide +kernel
  have final := tail.final outside
  subst t
  simp only [post, Bool.and_eq_true, beq_iff_eq] at facts
  have value := rep.2.2.1 10 (by decide)
  rw [facts.1.1.1] at value
  have memory := rep.2.2.2.2.1
  rw [facts.1.1.2] at memory
  have link := rep.2.2.1 1 (by decide)
  have stack := rep.2.2.1 2 (by decide)
  rw [facts.1.2] at link
  rw [facts.2] at stack
  exact ⟨ended, value, memory, link, stack, rep.2.1⟩

theorem eval_tensor_lookup {img : RV64Mixed.Image} {P : NoCompiler.Perm}
    {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0x896e0) (live : s.integer.exit = none)
    (run : Core.Run (RV64Mixed.Step img P) (fun u => u.integer.pc ∈ tensorLookup.map Row.pc) s t) :
    t.integer.pc = 0x89700 ∧ t.integer.reg 10 = 24 * s.integer.reg 11 + lookupTensorBase s.integer ∧
      t.integer.mem = s.integer.mem := by
  obtain ⟨done, a0, mem, _, _, _⟩ := eval_tensor_lookup_effect image pc live run
  exact ⟨done, a0, mem⟩

def EvalLookupPC (s : State) : Prop := s.pc ∈ tensorLookup.map Row.pc ∨ s.pc = 0x89700

private theorem tensor_lookup_no_ecall {img : RV64Mixed.Image} {p : Word}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (inside : p ∈ tensorLookup.map Row.pc) : img.fetch p ≠ some (.ordinary, 0x73) := by
  obtain ⟨row, member, eq⟩ := List.mem_map.mp inside
  have valid : tensorLookup.all (fun r =>
    fetchG Person.Orig.getL 0x8341c r.pc != some (.ordinary, 0x00000073)) = true := by decide +kernel
  have outside : tensorLookup.all (fun r =>
    decide (¬ Person.ConvHot.Dc.mem r.pc ∧ ¬ Person.ConvHot.Dq.mem r.pc)) = true := by decide
  have source : Person.Orig.imgL.fetch row.pc ≠ some (.ordinary, 0x73) := by
    rw [Person.Orig.fetchL]
    exact bne_iff_ne.mp (List.all_eq_true.mp valid row member)
  rw [← eq]
  rcases image with rfl | rfl
  · exact source
  · have zone := of_decide_eq_true (List.all_eq_true.mp outside row member)
    exact fun impossible => source ((Person.ConvHot.hfetch _ zone.1 zone.2).trans impossible)

private theorem tensor_lookup_process_prefix {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => c.cpu.integer.pc ∈ tensorLookup.map Row.pc) s t) :
    Core.Run (RV64Mixed.Step img Perm.top) (fun c => c.integer.pc ∈ tensorLookup.map Row.pc) s.cpu t.cpu := by
  induction run with
  | done stop => exact .done stop
  | step active one _ ih =>
    exact .step active (LinuxProcess.hardware_projection (tensor_lookup_no_ecall image active) one).1 ih

/-- The live GetEvalTensor call obtains the rank-bearing runtime record and
returns it to the actual caller without modifying the memory. -/
theorem eval_tensor_process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x896e0) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ EvalLookupPC (s.cpu.integer.setPc (s.cpu.integer.reg 1)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => EvalLookupPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧
      t.cpu.integer.reg 10 = 24 * s.cpu.integer.reg 11 + lookupTensorBase s.cpu.integer ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      t.cpu.integer.exit = none := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨u, _, body, tail, _, _⟩ := n.split
    (inner := fun c : LinuxProcess.Config OS => c.cpu.integer.pc ∈ tensorLookup.map Row.pc)
    (fun _ h => Or.inl h)
  obtain ⟨atReturn, obj, mem, linkReg, sp, alive⟩ :=
    eval_tensor_lookup_effect image entry live (tensor_lookup_process_prefix image body)
  cases tail with
  | done outside => exact (outside (Or.inr atReturn)).elim
  | @step n _ v _ _ one rest =>
    have effect := Person.Program.Tensor.EvalFrame.ordinary_process_effect image atReturn (raw := 0x00008067)
      (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
      (show RV64Mixed.decodeFetched (.ordinary, 0x00008067) =
        some (.integer (.jalr 0 1 0)) by decide) (by decide)
      (endState := u.cpu.integer.setPc (s.cpu.integer.reg 1))
      (by
        simp only [RV64Mixed.execInteger, RV64.Lower.setReg_zero, linkReg]
        change (if aligned ((s.cpu.integer.reg 1 + 0) &&& ~~~1#64) 2 then
          some (u.cpu.integer.setPc ((s.cpu.integer.reg 1 + 0) &&& ~~~1#64)) else none) = _
        have zero : s.cpu.integer.reg 1 + (0 : Word) = s.cpu.integer.reg 1 := BitVec.add_zero _
        have masked : s.cpu.integer.reg 1 &&& ~~~1#64 = s.cpu.integer.reg 1 := and_not_one_of_aligned link
        rw [zero, masked]
        have half : aligned (s.cpu.integer.reg 1) 2 := by unfold aligned at link ⊢; omega
        rw [ite_eq_left half]) one
    have returns : v.cpu.integer.pc = s.cpu.integer.reg 1 := congrArg State.pc effect
    have outside : ¬ EvalLookupPC v.cpu.integer := by
      intro bad
      apply outsideLink
      unfold EvalLookupPC at bad ⊢
      rw [returns] at bad
      exact bad
    have finish := rest.final outside
    subst t
    refine ⟨returns, ?_, ?_, ?_, ?_⟩
    · rw [effect, State.setPc_reg, obj]
    · rw [effect, State.setPc_mem, mem]
    · rw [effect, State.setPc_reg, sp]
    · rw [effect, State.setPc_exit, alive]

#print axioms eval_tensor_process

private def vectorReads (m : Mem) (k : Nat) : List (Word × Nat) :=
  let model := offset32 m 0x16e50
  let modelTable := model - loadVal .lw m model
  let graphField := model + field16 m model 8
  let graphs := offset32 m graphField
  let graph := offset32 m (graphs + 4)
  let graphTable := graph - loadVal .lw m graph
  let tensorField := graph + field16 m graph 4
  [(0x16e50, 4), (model, 4), (modelTable + 8, 2), (graphField, 4), (graphs + 4, 4),
    (graph, 4), (graphTable + 4, 2), (tensorField, 4),
    (tensors m + 4 + BitVec.ofNat 64 (4*k), 4)]

private def vectorReadsOk (m : Mem) : Bool :=
  (List.range 89).all fun k => (vectorReads m k).all fun (a, n) =>
    decide (0x10000 ≤ a.toNat ∧ a.toNat + n ≤ 0x8241c)

private theorem vectorReadsL : vectorReadsOk (imageMem Person.Orig.elfL fileL) = true := by decide +kernel
private theorem vectorReadsR : vectorReadsOk (imageMem Person.ConvHot.elfP fileR) = true := by decide +kernel

/-- FlatBuffers vector lookup for each checked model tensor uses only the
readonly ELF byte mapping. -/
theorem tensor_at_live {image runtime : Mem} {k : Nat}
    (boundImage : image = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      image = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (index : k < 89)
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c → runtime a = image a) :
    tensors runtime = tensors image ∧ tensorAt runtime k = tensorAt image k := by
  have scan : vectorReadsOk image = true := by
    rcases boundImage with rfl | rfl
    · rw [funext imageMemL]; exact vectorReadsL
    · rw [funext imageMemR]; exact vectorReadsR
  have certified := List.all_eq_true.mp scan k (List.mem_range.mpr index)
  have equal {a : Word} (op : LdOp) (atRead : (a, op.width) ∈ vectorReads image k) :
      loadVal op runtime a = loadVal op image a := by
    have bounds : 0x10000 ≤ a.toNat ∧ a.toNat + op.width ≤ 0x8241c :=
      of_decide_eq_true (List.all_eq_true.mp certified _ atRead)
    apply loadVal_congr
    apply readLE_congr
    intro i hi
    have offset : (BitVec.ofNat 64 i).toNat = i :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have add : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, offset, Nat.mod_eq_of_lt (by omega)]
    exact readonly _ (by rw [add]; omega) (by rw [add]; omega)
  let model := offset32 image 0x16e50
  let graphs := offset32 image (model + field16 image model 8)
  let graph := offset32 image (graphs + 4)
  have modelPtr : offset32 runtime 0x16e50 = model := by
    unfold model offset32
    rw [equal .lwu (by simp [vectorReads, LdOp.width])]
  have graphVec : offset32 runtime (model + field16 runtime model 8) = graphs := by
    have field : field16 runtime model 8 = field16 image model 8 := by
      unfold field16
      rw [equal .lw (by simp [vectorReads, model, LdOp.width])]
      exact equal .lhu (by simp [vectorReads, model, LdOp.width])
    rw [field]
    unfold graphs offset32
    rw [equal .lwu (by simp [vectorReads, model, LdOp.width])]
  have graphPtr : offset32 runtime (graphs + 4) = graph := by
    unfold graph offset32
    rw [equal .lwu (by simp [vectorReads, graphs, model, LdOp.width])]
  have table : tensors runtime = tensors image := by
    unfold tensors
    dsimp only
    rw [modelPtr, graphVec, graphPtr]
    change offset32 runtime (graph + field16 runtime graph 4) =
      offset32 image (graph + field16 image graph 4)
    have field : field16 runtime graph 4 = field16 image graph 4 := by
      unfold field16
      rw [equal .lw (by simp [vectorReads, graph, graphs, model, LdOp.width])]
      exact equal .lhu (by simp [vectorReads, graph, graphs, model, LdOp.width])
    rw [field]
    unfold offset32
    rw [equal .lwu (by simp [vectorReads, graph, graphs, model, LdOp.width])]
  refine ⟨table, ?_⟩
  unfold tensorAt
  rw [table]
  unfold offset32
  rw [equal .lwu (by simp [vectorReads, LdOp.width])]

#print axioms tensor_at_live

section DescriptorSelection
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse NoCompiler.Rel.Gen

private def descriptorCode : Code :=
  ⟨0x874fc, #[0x017cf5b3#32, 0x00b50533#32, 0x00456583#32, 0x00450513#32, 0x00b50d33#32]⟩

def descriptorDomain : Dom := [(0x874fc, 20)]

private def descriptorCuts : List (Word × Nat) := [(0x87510, 1)]

private def descriptorTree : Gen.Replay :=
  .next 0x874fc 0x017cf5b3 (.next 0x87500 0x00b50533 (.next 0x87504 0x00456583
    (.next 0x87508 0x00450513 (.next 0x8750c 0x00b50d33 (.stop (some 0x87510))))))

private def descriptorBase : Tm := .rop .add (.var 10) (.rop .and (.var 23) (.var 25))

private def descriptorResult : Tm :=
  .rop .add (.rop .add descriptorBase
    (.ld .lwu (.mvar 0) (.rop .add descriptorBase (.lit 4)))) (.lit 4)

private theorem descriptorBinding {img : RV64Mixed.Image}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) :
    bindB img descriptorCode = true := by
  have left : bindB Person.Orig.imgL descriptorCode = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Orig.imgL.fetch), left]
    intro k hk
    have unchanged : (List.range descriptorCode.words.size).all (fun k =>
      let p := descriptorCode.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ safe.1 safe.2).symm

/-- The linked allocator computes the tensor descriptor from the actual
vector and bounded byte offset. The only data access is the vector entry. -/
theorem select_tensor_descriptor {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {k : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x874fc) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (vector : s.cpu.integer.reg 10 = tensors s.cpu.integer.mem)
    (index : s.cpu.integer.reg 25 &&& s.cpu.integer.reg 23 = BitVec.ofNat 64 (4*k))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom descriptorDomain c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x87510 ∧ t.cpu.integer.exit = none ∧
      t.cpu.integer.reg 26 = tensorAt s.cpu.integer.mem k ∧
      t.cpu.integer.mem = s.cpu.integer.mem := by
  have plain := Person.Program.Caller.Provenance.contiguous_aligned_process_run (n := 5)
    (descriptorBinding image) (by decide) (by decide +kernel) run (by rw [pc]; decide)
  have rep := Gen.entrySide_rep (M := mach descriptorCode) 1 s.cpu.integer 0x874fc pc live trivial
  obtain ⟨_, counted⟩ := Core.Run.toN plain
  let outs := (play descriptorCode descriptorDomain descriptorCuts 5 0x874fc [] descriptorTree).getD []
  have outputs : outs.all (fun o => o.1.pc == some 0x87510 &&
      Gen.get o.1 26 == descriptorResult && o.1.mem == .mvar 0) = true := by decide +kernel
  obtain ⟨u, _, result, _, tail, _⟩ := applyPlan (fun _ _ h => h)
    (full := descriptorCode) (slice := descriptorCode) (D := descriptorDomain)
    (cuts := descriptorCuts) (entry := 0x874fc) (seed := [])
    (fuel := 5) (tree := descriptorTree) (by decide +kernel) rep link
    (by simp [Path.Holds]) counted
    (Post := fun v => v.pc = 0x87510 ∧ v.exit = none ∧
      v.reg 26 = tensorAt s.cpu.integer.mem k ∧ v.mem = s.cpu.integer.mem)
    (fun o member _ v represented => by
      have cert := List.all_eq_true.mp outputs o member
      simp only [Bool.and_eq_true, beq_iff_eq] at cert
      have reg := represented.2.2.1 26 (by decide)
      rw [cert.1.2] at reg
      let base := s.cpu.integer.reg 10 + (s.cpu.integer.reg 23 &&& s.cpu.integer.reg 25)
      change v.reg 26 = base + loadVal .lwu s.cpu.integer.mem (base + 4) + 4 at reg
      have reorder : base + loadVal .lwu s.cpu.integer.mem (base + 4) + 4 =
          offset32 s.cpu.integer.mem (base + 4) := by
        unfold offset32
        bv_omega
      rw [reorder] at reg
      unfold base at reg
      rw [BitVec.and_comm (s.cpu.integer.reg 23) (s.cpu.integer.reg 25)] at reg
      have mem := represented.2.2.2.2.1
      rw [cert.2] at mem
      have a : tensors s.cpu.integer.mem + BitVec.ofNat 64 (4*k) + 4 =
          tensors s.cpu.integer.mem + 4 + BitVec.ofNat 64 (4*k) := by bv_omega
      rw [vector, index, a] at reg
      exact ⟨pc_of_output represented cert.1.1, represented.2.1, reg, mem⟩)
  have outside : ¬ inDom descriptorDomain u :=
    fun h => (by decide : ¬ descriptorDomain.mem 0x87510) (result.1 ▸ h.1)
  have final := tail.final outside
  rw [final]
  exact result

#print axioms select_tensor_descriptor

end DescriptorSelection

private def conversionRows : List Row := [
  ⟨0x87510, (.ordinary, 0x000ab023)⟩, ⟨0x87514, (.ordinary, 0xfe0abc23)⟩,
  ⟨0x87518, (.ordinary, 0xfe0ab823)⟩, ⟨0x8751c, (.ordinary, 0x000d2503)⟩,
  ⟨0x87520, (.ordinary, 0x40ad05b3)⟩, ⟨0x87524, (.ordinary, 0x0005d603)⟩,
  ⟨0x87528, (.ordinary, 0x00000513)⟩, ⟨0x8752c, (.ordinary, 0x00700693)⟩,
  ⟨0x87530, (.ordinary, 0x00d66a63)⟩, ⟨0x87534, (.ordinary, 0x0065d503)⟩,
  ⟨0x87538, (.ordinary, 0x00050663)⟩, ⟨0x8753c, (.ordinary, 0x00ad0533)⟩,
  ⟨0x87540, (.ordinary, 0x00054503)⟩, ⟨0x87544, (.ordinary, 0x60451513)⟩,
  ⟨0x87548, (.ordinary, 0x000a8593)⟩, ⟨0x8754c, (.ordinary, 0xffffe097)⟩,
  ⟨0x87550, (.ordinary, 0x974080e7)⟩, ⟨0x87554, (.ordinary, 0x0c051263)⟩,
  ⟨0x87558, (.ordinary, 0x000d2503)⟩, ⟨0x8755c, (.ordinary, 0x40ad0533)⟩,
  ⟨0x87560, (.ordinary, 0x00055583)⟩, ⟨0x87564, (.ordinary, 0x00900613)⟩,
  ⟨0x87568, (.ordinary, 0x02c5e063)⟩, ⟨0x8756c, (.ordinary, 0x00855503)⟩,
  ⟨0x87570, (.ordinary, 0x00050e63)⟩, ⟨0x87574, (.ordinary, 0x00ad0533)⟩,
  ⟨0x87578, (.ordinary, 0x00052503)⟩, ⟨0x8757c, (.ordinary, 0x02251513)⟩,
  ⟨0x87580, (.ordinary, 0x02055513)⟩, ⟨0x87584, (.ordinary, 0x0080006f)⟩,
  ⟨0x87588, (.ordinary, 0x00000513)⟩, ⟨0x8758c, (.ordinary, 0x00a98533)⟩,
  ⟨0x87590, (.ordinary, 0x00456583)⟩, ⟨0x87594, (.ordinary, 0x00450513)⟩,
  ⟨0x87598, (.ordinary, 0x00b50533)⟩, ⟨0x8759c, (.ordinary, 0x00052583)⟩,
  ⟨0x875a0, (.ordinary, 0x40b505b3)⟩, ⟨0x875a4, (.ordinary, 0x0005d603)⟩,
  ⟨0x875a8, (.ordinary, 0x03866663)⟩, ⟨0x875ac, (.ordinary, 0x0045d583)⟩,
  ⟨0x875b0, (.ordinary, 0x02058263)⟩, ⟨0x875b4, (.ordinary, 0x00b50533)⟩,
  ⟨0x875b8, (.ordinary, 0x00056583)⟩, ⟨0x875bc, (.ordinary, 0x00b505b3)⟩,
  ⟨0x875c0, (.ordinary, 0x0005a603)⟩, ⟨0x875c4, (.ordinary, 0x00000513)⟩,
  ⟨0x875c8, (.ordinary, 0x00060863)⟩, ⟨0x875cc, (.ordinary, 0x00458513)⟩,
  ⟨0x875d0, (.ordinary, 0x0080006f)⟩, ⟨0x875d4, (.ordinary, 0x00000513)⟩,
  ⟨0x875d8, (.ordinary, 0xff0a8593)⟩, ⟨0x875dc, (.ordinary, 0x00a5b023)⟩,
  ⟨0x84ec0, (.ordinary, 0xff010113)⟩, ⟨0x84ec4, (.ordinary, 0x00113423)⟩,
  ⟨0x84ec8, (.ordinary, 0x01600693)⟩, ⟨0x84ecc, (.ordinary, 0x00050613)⟩,
  ⟨0x84ed0, (.ordinary, 0x02a6e863)⟩, ⟨0x84ed4, (.ordinary, 0x00060537)⟩,
  ⟨0x84ed8, (.ordinary, 0x46850513)⟩, ⟨0x84edc, (.ordinary, 0x20a64533)⟩,
  ⟨0x84ee0, (.ordinary, 0x00052503)⟩, ⟨0x84ee4, (.ordinary, 0x00050067)⟩,
  ⟨0x84f40, (.ordinary, 0x00000513)⟩, ⟨0x84f44, (.ordinary, 0x00200613)⟩,
  ⟨0x84f48, (.ordinary, 0x00c5a023)⟩, ⟨0x84f4c, (.ordinary, 0x00813083)⟩,
  ⟨0x84f50, (.ordinary, 0x01010113)⟩, ⟨0x84f54, (.ordinary, 0x00008067)⟩,
  ⟨0x84fe8, (.ordinary, 0x00000513)⟩, ⟨0x84fec, (.ordinary, 0x00900613)⟩,
  ⟨0x84ff0, (.ordinary, 0x00c5a023)⟩, ⟨0x84ff4, (.ordinary, 0x00813083)⟩,
  ⟨0x84ff8, (.ordinary, 0x01010113)⟩, ⟨0x84ffc, (.ordinary, 0x00008067)⟩]

def AllocatorTypePC (s : State) : Prop := s.pc ∈ conversionRows.map Row.pc

private def conversionSafe (row : Row) : Bool :=
  match RV64Mixed.decodeFetched row.raw with
  | some (.integer instr) => decide (row.raw.1 = .ordinary ∧ row.raw.2 ≠ 0x73 ∧
      instrDst instr ≠ some 21 ∧ instrDst instr ≠ some 26)
  | _ => false

private theorem conversionRowsSafe : conversionRows.all conversionSafe = true := by decide +kernel

private theorem conversionRowsBound {img : RV64Mixed.Image}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) :
    conversionRows.all (fun r => img.fetch r.pc == some r.raw) = true := by
  have source : conversionRows.all (fun r => Person.Orig.imgL.fetch r.pc == some r.raw) = true := by
    rw [Person.Orig.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact source
  · apply List.all_eq_true.mpr
    intro row member
    have unchanged : conversionRows.all (fun r =>
      decide (¬ Person.ConvHot.Dc.mem r.pc ∧ ¬ Person.ConvHot.Dq.mem r.pc)) = true := by decide
    have outside := of_decide_eq_true (List.all_eq_true.mp unchanged row member)
    rw [← Person.ConvHot.hfetch _ outside.1 outside.2]
    exact List.all_eq_true.mp source row member

/-- The selected descriptor and live eval record survive the actual
allocator type-conversion and buffer-selection interval for model types 2 and 9. -/
theorem descriptor_survives_conversion {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (run : Core.Steps (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => AllocatorTypePC c.cpu.integer) s t) :
    t.cpu.integer.reg 21 = s.cpu.integer.reg 21 ∧ t.cpu.integer.reg 26 = s.cpu.integer.reg 26 := by
  induction run with
  | refl => exact ⟨rfl, rfl⟩
  | @step a b _ active one _ ih =>
    obtain ⟨row, member, pc⟩ := List.mem_map.mp active
    have verified := List.all_eq_true.mp conversionRowsSafe row member
    unfold conversionSafe at verified
    split at verified
    case _ instr dec =>
      have facts := of_decide_eq_true verified
      have read : img.fetch a.cpu.integer.pc = some row.raw := by
        rw [← pc]
        exact beq_iff_eq.mp (List.all_eq_true.mp (conversionRowsBound image) row member)
      have ordinary : img.fetch a.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
        rw [read]
        intro e
        exact facts.2.1 (congrArg Prod.snd (Option.some.inj e))
      have integer := execInteger_of_bound read dec (LinuxProcess.hardware_projection ordinary one).1
      exact ⟨ih.1.trans (execInteger_reg_other integer facts.2.2.1),
        ih.2.trans (execInteger_reg_other integer facts.2.2.2)⟩
    · contradiction

#print axioms descriptor_survives_conversion

namespace SelectDims
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse NoCompiler.Rel.Gen

def code : Code := ⟨0x875e0, #[0x000d2503#32, 0x40ad05b3#32, 0x0005d603#32, 0x00048513#32, 0xe9866ee3#32, 0x0045d583#32, 0x00048513#32, 0xe80588e3#32, 0x00bd0533#32, 0x00056583#32, 0x00b50533#32, 0x00001097#32, 0xbe0080e7#32]⟩
def domain : Dom := [(0x875e0, 48)]
def cuts : List (Word × Nat) := [(0x8748c, 1), (0x87610, 1)]
def entry : Word := 0x875e0
def fuel : Nat := 13
def tree : Gen.Replay :=
  (.next 0x875e0 0x000d2503 (.next 0x875e4 0x40ad05b3 (.next 0x875e8 0x0005d603 (.next 0x875ec 0x00048513 (.fork 0x875f0 0xe9866ee3 (.stop (some 0x8748c)) (.next 0x875f4 0x0045d583 (.next 0x875f8 0x00048513 (.fork 0x875fc 0xe80588e3 (.stop (some 0x8748c)) (.next 0x87600 0x00bd0533 (.next 0x87604 0x00056583 (.next 0x87608 0x00b50533 (.next 0x8760c 0x00001097 (.stop (some 0x87610))))))))))))))

private def outs := (play code domain cuts fuel entry [] tree).getD []

private def tab : Tm := .rop .add (.var 26) (.rop .mul (.lit (-1)) (.ld .lw (.mvar 0) (.var 26)))
private def len : Tm := .br .bltu (.ld .lhu (.mvar 0) tab) (.var 24)
private def off : Tm := .ld .lhu (.mvar 0) (.rop .add tab (.lit 4))
private def absent : Tm := .br .beq off (.lit 0)
private def addr : Tm := .rop .add (.var 26) off
private def dims : Tm := .rop .add addr (.ld .lwu (.mvar 0) addr)

private def validOutput (output : Side × Path) : Bool :=
  let o := output.1
  let p := output.2
  o.mem == .mvar 0 && Gen.get o 21 == .var 21 &&
    ((o.pc == some 0x8748c && Gen.get o 10 == .var 9 &&
       (p.contains (len, true) || p.contains (absent, true))) ||
     (o.pc == some 0x87610 && Gen.get o 10 == dims && Gen.get o 1 == .lit 0x8860c &&
       p.contains (len, false) && p.contains (absent, false)))

private theorem replayChecked : (play code domain cuts fuel entry [] tree).isSome = true := by decide +kernel
private theorem outputsChecked : outs.all validOutput = true := by decide +kernel

private theorem value {s t : State} {o : Side} {term : Tm} (r : Reg)
    (rep : Rep (mach code) 1 (Gen.entryEnv (M := mach code) s) o t)
    (reg : Gen.get o r.val = term) :
    t.reg r = term.W (Gen.entryEnv (M := mach code) s) := by
  have h := rep.2.2.1 r.val r.isLt
  rw [reg] at h
  change NoCompiler.Rel.regN t r.val = _ at h
  simpa only [NoCompiler.Rel.regN, r.isLt, dite_true] using h

structure Result (s t : State) : Prop where
  live : t.exit = none
  mem : t.mem = s.mem
  slot : t.reg 21 = s.reg 21
  dims : t.reg 10 = shapeAt s.mem (s.reg 26)
  target : t.pc = 0x8748c ∨ (t.pc = 0x87610 ∧ t.reg 1 = 0x8860c)

/-- The linked allocator's dimension-selection block implements FlatBuffers
shape lookup and the empty-shape fallback. The non-empty branch reaches
the identity conversion's call instruction. -/
theorem select {s t : State}
    (pc : s.pc = entry) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (empty : s.reg 9 = 0x60b60) (threshold : s.reg 24 = 5)
    (run : Core.Run (ReplaceCtxRV64.stepOf code) (inDom domain) s t) :
    Result s t := by
  let ρ := Gen.entryEnv (M := mach code) s
  have rep : Rep (mach code) 1 ρ (entrySide entry) s :=
    Gen.entrySide_rep (M := mach code) 1 s entry pc live trivial
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨u, _, properties, _, tail, _⟩ := applyPlan
    (fun _ _ h => h) replayChecked rep link (by simp [Path.Holds]) counted
    (Post := Result s) (fun o member hp v represented => by
      have obs := List.all_eq_true.mp outputsChecked o member
      simp only [validOutput, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        List.contains_iff_mem] at obs
      have read : o.1.mem.M ρ = s.mem := by rw [obs.1.1]; rfl
      have preserve := represented.2.2.2.2.1.trans read
      have stack := value 21 represented obs.1.2
      have baseEq : tab.W ρ = s.reg 26 - loadVal .lw s.mem (s.reg 26) := by
        change s.reg 26 + (-1 : Word) * loadVal .lw s.mem (s.reg 26) = _
        change s.reg 26 + (-1#64) * loadVal .lw s.mem (s.reg 26) = _
        rw [← BitVec.neg_eq_neg_one_mul, BitVec.sub_eq_add_neg]
      have lenEq : len.B ρ = ((field16 s.mem (s.reg 26) 0).ult 5) := by
        change (loadVal .lhu s.mem (tab.W ρ)).ult (s.reg 24) = _
        rw [baseEq, threshold]
        unfold field16
        have zero : s.reg 26 - loadVal .lw s.mem (s.reg 26) + (0 : Word) =
            s.reg 26 - loadVal .lw s.mem (s.reg 26) := BitVec.add_zero _
        rw [zero]
      have offEq : off.W ρ = field16 s.mem (s.reg 26) 4 := by
        change loadVal .lhu s.mem (tab.W ρ + 4) = _
        rw [baseEq]
        rfl
      have absentEq : absent.B ρ = (field16 s.mem (s.reg 26) 4 == (0 : Word)) := by
        change (off.W ρ == (0 : Word)) = _
        rw [offEq]
      have addrEq : addr.W ρ = s.reg 26 + field16 s.mem (s.reg 26) 4 := by
        change s.reg 26 + off.W ρ = _
        rw [offEq]
      refine ⟨represented.2.1, preserve, stack, ?_, ?_⟩
      · rcases obs.2 with ⟨⟨_, result⟩, reached⟩ | ⟨⟨⟨⟨_, result⟩, _⟩, hlen⟩, hoff⟩
        · have fallback : field16 s.mem (s.reg 26) 0 < 5 ∨ field16 s.mem (s.reg 26) 4 = 0 := by
            rcases reached with low | missing
            · left
              have cut := hp _ low
              rw [lenEq] at cut
              exact BitVec.ult_iff_toNat_lt.mp cut
            · right
              have cut := hp _ missing
              rw [absentEq] at cut
              exact beq_iff_eq.mp cut
          rw [shapeAt, ite_eq_left fallback]
          exact (value 10 represented result).trans empty
        · have cutLen := hp _ hlen
          have cutOff := hp _ hoff
          rw [lenEq] at cutLen
          rw [absentEq] at cutOff
          have nonempty : ¬ (field16 s.mem (s.reg 26) 0 < 5 ∨ field16 s.mem (s.reg 26) 4 = 0) := by
            intro yes
            rcases yes with low | missing
            · have hit := BitVec.ult_iff_toNat_lt.mpr low
              exact Bool.false_ne_true (cutLen.symm.trans hit)
            · rw [missing] at cutOff
              contradiction
          rw [shapeAt, ite_eq_right nonempty]
          have data := value 10 represented result
          change v.reg 10 = addr.W ρ + loadVal .lwu s.mem (addr.W ρ) at data
          rw [addrEq] at data
          exact data
      · rcases obs.2 with ⟨⟨here, _⟩, _⟩ | ⟨⟨⟨⟨here, _⟩, base⟩, _⟩, _⟩
        · exact Or.inl (pc_of_output represented here)
        · exact Or.inr ⟨pc_of_output represented here, value 1 represented base⟩)
  have outside : ¬ inDom domain u := by
    intro active
    rcases properties.target with here | ⟨here, _⟩
    · exact (by decide : ¬ domain.mem 0x8748c) (here ▸ active.1)
    · exact (by decide : ¬ domain.mem 0x87610) (here ▸ active.1)
  have final := tail.final outside
  subst t
  exact properties

private def readyRow (k : Nat) : Bool := Id.run do
  let pc := entry + BitVec.ofNat 64 (4*k)
  let some i := code.instr pc | return false
  let some succ := staticSuccs pc .ordinary (.integer i) | return false
  return succ.all (fun x => decide (aligned x 4))

private theorem coverage (u : State) (active : inDom domain u) (alignedPc : aligned u.pc 4) :
    ∃ i successors, code.instr u.pc = some i ∧
      staticSuccs u.pc .ordinary (.integer i) = some successors ∧
      ∀ p ∈ successors, aligned p 4 := by
  let dist := (u.pc - entry).toNat
  have size : dist < 48 := by
    simpa [domain, entry, dist, Shared.Dom.mem, Shared.Region.mem] using active.1
  have multiple : dist % 4 = 0 := by
    change u.pc.toNat % 4 = 0 at alignedPc
    unfold dist entry
    bv_omega
  have pc : u.pc = entry + BitVec.ofNat 64 (4 * (dist / 4)) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero multiple)]
    unfold dist
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have ready : (List.range 12).all readyRow = true := by decide +kernel
  have h := List.all_eq_true.mp ready _ (List.mem_range.mpr (by omega : dist / 4 < 12))
  unfold readyRow at h
  simp only [Id.run] at h
  split at h
  · rename_i i instruction
    split at h
    · rename_i successors branches
      exact ⟨i, successors, pc.symm ▸ instruction, pc.symm ▸ branches,
        fun p mem => of_decide_eq_true (List.all_eq_true.mp h p mem)⟩
    · contradiction
  · contradiction

private theorem binding {img : RV64Mixed.Image}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) : bindB img code = true := by
  have hb : bindB Person.Orig.imgL code = true := by
    rw [ReplaceMixedElf.bindB_eq, Person.Orig.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact hb
  · rw [ReplaceMixedElf.bindB_eq] at hb ⊢
    rw [bindF_congr (g := Person.Orig.imgL.fetch), hb]
    intro k hk
    let addr := code.base + BitVec.ofNat 64 (4*k)
    have unchanged : (List.range code.words.size).all (fun k =>
      let p := code.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch addr safe.1 safe.2).symm

theorem process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (empty : s.cpu.integer.reg 9 = 0x60b60) (threshold : s.cpu.integer.reg 24 = 5)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s t) :
    Result s.cpu.integer t.cpu.integer :=
  select pc live link empty threshold
    (Person.Program.Caller.Provenance.bound_aligned_process_run (binding image) coverage run (by rw [pc]; decide))

#print axioms process

end SelectDims

private theorem control_effect {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    {raw : BitVec 32} {i : Instr} {result : State}
    (fetch : img.fetch s.cpu.integer.pc = some (.ordinary, raw))
    (noSys : raw ≠ 0x00000073)
    (decode : RV64Mixed.decodeFetched (.ordinary, raw) = some (.integer i))
    (effect : RV64Mixed.execInteger .ordinary i s.cpu.integer = some result)
    (step : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) s t) :
    t.cpu.integer = result := by
  have safe : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [fetch]
    exact fun same => noSys (Prod.mk.inj (Option.some.inj same)).2
  have hardware := (LinuxProcess.hardware_projection safe step).1
  exact Option.some.inj ((execInteger_of_bound fetch decode hardware).symm.trans effect)

private theorem enter_identity {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x87610) (base : s.cpu.integer.reg 1 = 0x8860c)
    (one : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) s t) :
    t.cpu.integer = (s.cpu.integer.setReg 1 0x87614).setPc 0x881ec := by
  have fetch : img.fetch s.cpu.integer.pc = some (.ordinary, 0xbe0080e7) := by
    rw [pc]
    exact bound_instruction image (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
  refine control_effect fetch (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0xbe0080e7) =
      some (.integer (.jalr 1 1 (-1056))) by decide) ?_ one
  simp only [RV64Mixed.execInteger, pc, base]
  rfl

private theorem return_identity {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x881ec) (link : s.cpu.integer.reg 1 = 0x87614)
    (one : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) s t) :
    t.cpu.integer = s.cpu.integer.setPc 0x87614 := by
  have fetch : img.fetch s.cpu.integer.pc = some (.ordinary, 0x00008067) := by
    rw [pc]
    exact bound_instruction image (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
  refine control_effect fetch (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x00008067) =
      some (.integer (.jalr 0 1 0)) by decide) ?_ one
  simp only [RV64Mixed.execInteger, link, RV64.Lower.setReg_zero]
  rfl

private theorem jump_to_dims_store {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x87614)
    (one : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) s t) :
    t.cpu.integer = s.cpu.integer.setPc 0x8748c := by
  have fetch : img.fetch s.cpu.integer.pc = some (.ordinary, 0xe79ff06f) := by
    rw [pc]
    exact bound_instruction image (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
  refine control_effect fetch (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0xe79ff06f) =
      some (.integer (.jal 0 (-392))) by decide) ?_ one
  simp only [RV64Mixed.execInteger, pc, RV64.Lower.setReg_zero]
  rfl

/-- The selector, identity conversion, and store can be consumed as one
actual Linux segment inside an allocation iteration. -/
def InstallDimsPC (s : State) : Prop :=
  inDom SelectDims.domain s ∨ s.pc ∈ ([0x87610, 0x881ec, 0x87614, 0x8748c] : List Word)

private theorem take {σ : Type} {step : σ → σ → Prop} {D : σ → Prop} {s t : σ}
    (run : Core.Run step D s t) (inside : D s) : ∃ u, step s u ∧ Core.Run step D u t := by
  cases run with
  | done outside => contradiction
  | step _ one tail => exact ⟨_, one, tail⟩

private theorem withoutCount {σ : Type} {step : σ → σ → Prop} {D : σ → Prop}
    {s t : σ} {n : Nat} (run : Core.Run.N step D n s t) : Core.Run step D s t := by
  induction run with
  | done outside => exact .done outside
  | step inside one _ ih => exact .step inside one ih

theorem install_dims {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = SelectDims.entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (empty : s.cpu.integer.reg 9 = 0x60b60) (threshold : s.cpu.integer.reg 24 = 5)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => InstallDimsPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x87490 ∧
      loadVal .ld t.cpu.integer.mem (s.cpu.integer.reg 21 - 8) =
        shapeAt s.cpu.integer.mem (s.cpu.integer.reg 26) ∧
      (∀ x, 8 ≤ (x - (s.cpu.integer.reg 21 - 8)).toNat →
        t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨a, _, select, suffix, _, _⟩ :=
    counted.split (inner := fun c : LinuxProcess.Config OS => inDom SelectDims.domain c.cpu.integer)
      (fun _ inside => Or.inl inside)
  have computed := SelectDims.process image pc live link empty threshold select
  have finish (u : LinuxProcess.Config OS)
      (storePC : u.cpu.integer.pc = 0x8748c)
      (slot : u.cpu.integer.reg 21 = s.cpu.integer.reg 21)
      (dims : u.cpu.integer.reg 10 = shapeAt s.cpu.integer.mem (s.cpu.integer.reg 26))
      (mem : u.cpu.integer.mem = s.cpu.integer.mem)
      (before : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
        (fun c => InstallDimsPC c.cpu.integer) u t) :
      t.cpu.integer.pc = 0x87490 ∧
        loadVal .ld t.cpu.integer.mem (s.cpu.integer.reg 21 - 8) =
          shapeAt s.cpu.integer.mem (s.cpu.integer.reg 26) ∧
        (∀ x, 8 ≤ (x - (s.cpu.integer.reg 21 - 8)).toNat →
          t.cpu.integer.mem x = s.cpu.integer.mem x) := by
    obtain ⟨r, store, rest⟩ := take before (Or.inr (by rw [storePC]; decide))
    obtain ⟨out, wrote, frame⟩ := publish_dims image storePC store
    have outside : ¬ InstallDimsPC r.cpu.integer := by
      intro active
      rcases active with selected | control
      · exact (by decide : ¬ SelectDims.domain.mem 0x87490) (out ▸ selected.1)
      · exact (by decide : ¬ (0x87490 : Word) ∈ [0x87610, 0x881ec, 0x87614, 0x8748c]) (out ▸ control)
    have final := (Core.Run.toN rest).choose_spec.final outside
    subst t
    exact ⟨out, by rw [← slot, wrote, dims], fun x h => (frame x (by rwa [slot])).trans (congrFun mem x)⟩
  rcases computed.target with storePC | ⟨callPC, linkBase⟩
  · exact finish a storePC computed.slot computed.dims computed.mem (withoutCount suffix)
  · obtain ⟨b, enters, rest⟩ := take (withoutCount suffix) (Or.inr (by rw [callPC]; decide))
    have bEq := enter_identity image callPC linkBase enters
    have bPc : b.cpu.integer.pc = 0x881ec := congrArg State.pc bEq
    have bRa : b.cpu.integer.reg 1 = 0x87614 := by
      rw [bEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
    obtain ⟨c, returns, rest⟩ := take rest (Or.inr (by rw [bPc]; decide))
    have cEq := return_identity image bPc bRa returns
    have cPc : c.cpu.integer.pc = 0x87614 := congrArg State.pc cEq
    obtain ⟨d, jumps, rest⟩ := take rest (Or.inr (by rw [cPc]; decide))
    have dEq := jump_to_dims_store image cPc jumps
    refine finish d (congrArg State.pc dEq) ?_ ?_ ?_ rest
    · rw [dEq, State.setPc_reg, cEq, State.setPc_reg, bEq, State.setPc_reg,
        State.reg_setReg_other _ 1 _ 21 (by decide), computed.slot]
    · rw [dEq, State.setPc_reg, cEq, State.setPc_reg, bEq, State.setPc_reg,
        State.reg_setReg_other _ 1 _ 10 (by decide), computed.dims]
    · rw [dEq, State.setPc_mem, cEq, State.setPc_mem, bEq, State.setPc_mem,
        State.setReg_mem, computed.mem]

/-- The real allocator iteration installs the checked model pointer in
the live tensor. The index and tensor address come from its enclosing loop. -/
theorem install_model_dims {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    {elfMem : Mem} {k : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (boundImage : elfMem = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      elfMem = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (pc : s.cpu.integer.pc = SelectDims.entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (empty : s.cpu.integer.reg 9 = 0x60b60) (threshold : s.cpu.integer.reg 24 = 5)
    (index : k < 89) (descriptor : s.cpu.integer.reg 26 = tensorAt elfMem k)
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c → s.cpu.integer.mem a = elfMem a)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => InstallDimsPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x87490 ∧
      loadVal .ld t.cpu.integer.mem (s.cpu.integer.reg 21 - 8) =
        shapeAt elfMem (tensorAt elfMem k) ∧
      (∀ x, 8 ≤ (x - (s.cpu.integer.reg 21 - 8)).toNat →
        t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  obtain ⟨exit, stored, frame⟩ := install_dims image pc live link empty threshold run
  refine ⟨exit, stored.trans ?_, frame⟩
  rw [descriptor]
  exact shape_at_live boundImage index readonly

#print axioms install_model_dims

#print axioms install_dims

#print axioms eval_tensor_lookup
#print axioms publish_dims

open Person.Program.Caller.Provenance Person.Program.Caller.Plans in
/-- The image-derived rank discharges the live GetTensorShape length
obligation at every linked ConvEval call, once the runtime tensor lookup
has established the appropriate model pointer. -/
theorem shape_call_from_model {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {caller : State} {entry returned : LinuxProcess.Config OS} {call : HelperCall} {m : Mem} {k : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (boundImage : m = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      m = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (site : call ∈ helperCalls) (target : call.target = 0x909c8)
    (link : HelperEntry call caller entry.cpu.integer)
    (offset : call.outputOffset ≤ 192) (index : k < 89)
    (pointer : loadVal .ld entry.cpu.integer.mem (entry.cpu.integer.reg 11 + 8) = shapeAt m (tensorAt m k))
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c → entry.cpu.integer.mem a = m a)
    (pointerSep : ∀ i < 8, 8 ≤ (entry.cpu.integer.reg 11 + 8 + BitVec.ofNat 64 i -
      (entry.cpu.integer.reg 2 - 8)).toNat)
    (rankSep : ∀ i < 4, 8 ≤ (shapeAt m (tensorAt m k) + BitVec.ofNat 64 i -
      (entry.cpu.integer.reg 2 - 8)).toNat)
    (table : ∀ u, ShapeMemcpyEntry entry.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => Person.Program.Runtime.MemcpyWordcopy.ShapeCallPC c.cpu) entry returned) :
    returned.cpu.integer.pc = entry.cpu.integer.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow caller returned.cpu.integer := by
  refine Person.Program.Runtime.MemcpyWordcopy.shape_call_at_site image site target link ?_ table run
  intro _ prepared
  refine length_of_model_shape boundImage index offset prepared pointer ?_ pointerSep rankSep
  intro i hi
  let d := shapeAt m (tensorAt m k)
  obtain ⟨low, high, _⟩ := ranked boundImage index
  have size : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  have add : (d + BitVec.ofNat 64 i).toNat = d.toNat + i := by
    rw [BitVec.toNat_add, size, Nat.mod_eq_of_lt (by change d.toNat + 4 ≤ 0x8241c at high; omega)]
  change entry.cpu.integer.mem (d + BitVec.ofNat 64 i) = m (d + BitVec.ofNat 64 i)
  exact readonly _ (by rw [add]; change 0x10000 ≤ d.toNat at low; omega)
    (by rw [add]; change d.toNat + 4 ≤ 0x8241c at high; omega)

#print axioms shape_call_from_model

/-- Runtime predicate shared by readonly model-backed tensors and
tensors whose dimensions have been copied into writable storage. -/
def EvalTensorRank (memory : Mem) (tensor : Word) : Prop :=
  (loadVal .lw memory (loadVal .ld memory (tensor + 8))).toNat ≤ 4

/-- A bounded live GetEvalTensor lookup inherits the established rank
invariant of its array element at the actual return. -/
theorem eval_tensor_process_rank {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {count : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x896e0) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ EvalLookupPC (s.cpu.integer.setPc (s.cpu.integer.reg 1)))
    (index : (s.cpu.integer.reg 11).toNat < count)
    (ranks : ∀ i < count, EvalTensorRank s.cpu.integer.mem
      (24 * BitVec.ofNat 64 i + lookupTensorBase s.cpu.integer))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => EvalLookupPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧
      EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 10) ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by
  obtain ⟨returned, obj, mem, sp, _⟩ := eval_tensor_process image entry live link outsideLink run
  have rank := ranks (s.cpu.integer.reg 11).toNat index
  have atWord : BitVec.ofNat 64 (s.cpu.integer.reg 11).toNat = s.cpu.integer.reg 11 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [atWord] at rank
  exact ⟨returned, mem.symm ▸ (obj.symm ▸ rank), mem, sp⟩

#print axioms eval_tensor_process_rank

open Person.Program.Caller.Plans Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame in
def EvalContextCallPC (s : State) : Prop :=
  inDom (ContextStub.domain ⟨0x88080, 72, 0x04863303⟩) s ∨ s.pc = 0x8808c ∨ EvalLookupPC s

open Person.Program.Caller.Plans Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame in
/-- Resolve the live MicroInterpreterContext vtable and carry the rank
from the selected eval record through the virtual call back to ConvEval. -/
theorem context_eval_tensor_rank {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {obj : Word} {count : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x88080) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ EvalContextCallPC (s.cpu.integer.setPc (s.cpu.integer.reg 1)))
    (context : MicroContextLinked s.cpu.integer (s.cpu.integer.reg 10) obj)
    (slotBytes : ∀ j < 8, s.cpu.integer.mem (0x60dc0 + BitVec.ofNat 64 j) =
       (Person.Orig.elfL.byte (0x60dc0 + BitVec.ofNat 64 j)).getD 0)
    (index : (s.cpu.integer.reg 11).toNat < count)
    (ranks : ∀ i < count, EvalTensorRank s.cpu.integer.mem
      (24 * BitVec.ofNat 64 i + lookupTensorBase (s.cpu.integer.setReg 10 obj)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => EvalContextCallPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧
      EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 10) ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by
  let stub : ContextStub := ⟨0x88080, 72, 0x04863303⟩
  have site : stub ∈ contextStubs := by simp [stub, contextStubs]
  obtain ⟨binding, check⟩ := context_stub_effect site pc live link context
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨a, _, prepare, tail, _, _⟩ := n.split
    (inner := fun c : LinuxProcess.Config OS => inDom stub.domain c.cpu.integer) (fun _ h => Or.inl h)
  have bound : bindB img stub.code = true :=
    image.elim (fun h => h.symm ▸ binding.1) (fun h => h.symm ▸ binding.2)
  have plain := contiguous_aligned_process_run (n := 3)
    bound (by decide) (by decide +kernel) prepare (by rw [pc]; decide)
  obtain ⟨ready, aLive, aLink, aSP, aIndex⟩ :=
    prefixAtExit plain check (fun u proved current =>
      (by decide : ¬ stub.domain.mem (stub.entry + 12)) (proved.1.pc ▸ current.1))
  have aPc : a.cpu.integer.pc = 0x8808c := ready.pc
  have method : a.cpu.integer.reg 6 = 0x896e0 := by
    rw [ready.target]
    change read64 s.cpu.integer.mem 0x60dc0 = _
    have bytes : readLE s.cpu.integer.mem 0x60dc0 8 =
        readLE (fun a => (Person.Orig.elfL.byte a).getD 0) 0x60dc0 8 := readLE_congr slotBytes
    unfold read64
    rw [bytes, context_vtable_slots.2.1]
    rfl
  cases tail with
  | done outside => exact (outside (Or.inr (Or.inl aPc))).elim
  | @step _ _ b _ _ edge tail =>
    have invoke := ordinary_process_effect image aPc (raw := 0x00030067)
      (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
      (show RV64Mixed.decodeFetched (.ordinary, 0x00030067) =
        some (.integer (.jalr 0 6 0)) by decide) (by decide)
      (endState := a.cpu.integer.setPc 0x896e0)
      (by simp only [RV64Mixed.execInteger, aPc, method, RV64.Lower.setReg_zero]; rfl) edge
    have bPc : b.cpu.integer.pc = 0x896e0 := congrArg State.pc invoke
    have bLive : b.cpu.integer.exit = none := by rw [invoke, State.setPc_exit, aLive]
    have bLink : b.cpu.integer.reg 1 = s.cpu.integer.reg 1 := by rw [invoke, State.setPc_reg, aLink]
    have bSP : b.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by rw [invoke, State.setPc_reg, aSP]
    have bMem : b.cpu.integer.mem = s.cpu.integer.mem := by rw [invoke, State.setPc_mem, ready.mem]
    have bIndex : b.cpu.integer.reg 11 = s.cpu.integer.reg 11 := by rw [invoke, State.setPc_reg, aIndex]
    have bObj : b.cpu.integer.reg 10 = obj := by rw [invoke, State.setPc_reg, ready.object]
    have array : lookupTensorBase b.cpu.integer = lookupTensorBase (s.cpu.integer.setReg 10 obj) := by
      unfold lookupTensorBase lookupContext
      rw [bMem, bObj, State.setReg_mem, State.reg_setReg_same _ _ _ (by decide)]
    obtain ⟨v, _, lookup, rest, _, _⟩ := tail.split
      (inner := fun c : LinuxProcess.Config OS => EvalLookupPC c.cpu.integer) (fun _ h => Or.inr (Or.inr h))
    have block := eval_tensor_process_rank image bPc bLive (by rwa [bLink])
      (by
        unfold EvalLookupPC
        rw [State.setPc_pc, bLink]
        exact fun h => outsideLink (Or.inr (Or.inr h)))
      (by rwa [bIndex]) (fun i hi => bMem.symm ▸ (array.symm ▸ ranks i hi)) lookup
    have endPc := block.1.trans bLink
    have outside : ¬ EvalContextCallPC v.cpu.integer := by
      intro h
      apply outsideLink
      rcases h with entry | call | lookup
      · exact Or.inl ⟨endPc ▸ entry.1, live⟩
      · exact Or.inr (Or.inl (endPc.symm.trans call))
      · unfold EvalLookupPC at lookup
        rw [endPc] at lookup
        exact Or.inr (Or.inr lookup)
    have finish := rest.final outside
    subst t
    exact ⟨endPc, block.2.1, block.2.2.1.trans bMem, block.2.2.2.trans bSP⟩

#print axioms context_eval_tensor_rank

section NodeOutput
open Person.Program.Caller.Plans Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open NoCompiler.Rel.Gen

private def outputCode : Code :=
  ⟨0x909b4, #[0x0085b583#32, 0x20b645b3#32, 0x0045a583#32, 0xffff7317#32]⟩

private def outputDomain : Dom := [(0x909b4, 16)]
private def outputCuts : List (Word × Nat) := [(0x909c4, 1)]

private def outputTree : Gen.Replay :=
  .next 0x909b4 0x0085b583 (.next 0x909b8 0x20b645b3
    (.next 0x909bc 0x0045a583 (.next 0x909c0 0xffff7317 (.stop (some 0x909c4)))))

/-- GetEvalOutput obtains a tensor number from the node's output int array. -/
def nodeOutputIndex (s : State) : Word :=
  let base := loadVal .ld s.mem (s.reg 11 + 8)
  loadVal .lw s.mem (base + 4 * s.reg 12 + 4)

private def outputIndexTerm : Tm :=
  let base := Tm.ld .ld (.mvar 0) (.rop .add (.var 11) (.lit 8))
  .ld .lw (.mvar 0) (.rop .add (.rop .add (.rop .mul (.lit 4) (.var 12)) base) (.lit 4))

private theorem outputBinding {img : RV64Mixed.Image}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) : bindB img outputCode = true := by
  have left : bindB Person.Orig.imgL outputCode = true := by rw [bindB_eq, Person.Orig.fetchL]; decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Orig.imgL.fetch), left]
    intro k hk
    have checked : (List.range outputCode.words.size).all (fun k =>
      let p := outputCode.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have zones := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm

private structure OutputSetup (s t : State) : Prop where
  pc : t.pc = 0x909c4
  live : t.exit = none
  mem : t.mem = s.mem
  handle : t.reg 10 = s.reg 10
  index : t.reg 11 = nodeOutputIndex s
  link : t.reg 1 = s.reg 1
  sp : t.reg 2 = s.reg 2
  target : t.reg 6 = 0x879c0

private theorem output_setup {s t : State}
    (pc : s.pc = 0x909b4) (live : s.exit = none)
    (link : aligned (s.reg 1) 4)
    (run : Core.Run (ReplaceCtxRV64.stepOf outputCode) (inDom outputDomain) s t) :
    OutputSetup s t := by
  have checked : ((play outputCode outputDomain outputCuts 4 0x909b4 [] outputTree).getD []).all
      (fun o => o.1.pc == some 0x909c4 && o.1.mem == .mvar 0 && Gen.get o.1 10 == .var 10 &&
        Gen.get o.1 11 == outputIndexTerm && Gen.get o.1 1 == .var 1 && Gen.get o.1 2 == .var 2 &&
        Gen.get o.1 6 == .lit 0x879c0) = true := by decide +kernel
  have rep := Gen.entrySide_rep (M := mach outputCode) 1 s 0x909b4 pc live trivial
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨u, _, result, _, tail, _⟩ := applyPlan (fun _ _ h => h)
    (full := outputCode) (slice := outputCode) (D := outputDomain) (cuts := outputCuts)
    (entry := 0x909b4) (seed := []) (fuel := 4) (tree := outputTree)
    (by decide +kernel) rep link (by simp [Path.Holds]) n (Post := OutputSetup s)
    (fun o member _ v represented => by
      have facts := List.all_eq_true.mp checked _ member
      simp only [Bool.and_eq_true, beq_iff_eq] at facts
      obtain ⟨⟨⟨⟨⟨⟨atPc, mem⟩, handle⟩, index⟩, ra⟩, sp⟩, target⟩ := facts
      have m := represented.2.2.2.2.1
      have r10 := represented.2.2.1 10 (by decide)
      have r11 := represented.2.2.1 11 (by decide)
      have r1 := represented.2.2.1 1 (by decide)
      have r2 := represented.2.2.1 2 (by decide)
      have r6 := represented.2.2.1 6 (by decide)
      rw [mem] at m
      rw [handle] at r10
      rw [index] at r11
      rw [ra] at r1
      rw [sp] at r2
      rw [target] at r6
      refine ⟨pc_of_output represented atPc, represented.2.1, m, r10, ?_, r1, r2, r6⟩
      let base := loadVal .ld s.mem (s.reg 11 + 8)
      change v.reg 11 = loadVal .lw s.mem (4 * s.reg 12 + base + 4) at r11
      rw [BitVec.add_comm (4 * s.reg 12) base] at r11
      exact r11)
  have outside : ¬ inDom outputDomain u := fun h => (by decide : ¬ outputDomain.mem 0x909c4) (result.pc ▸ h.1)
  have final := tail.final outside
  subst t
  exact result

private def OutputWrapperPC (s : State) : Prop := inDom outputDomain s ∨ s.pc = 0x909c4

private theorem output_wrapper_process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909b4) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => OutputWrapperPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x88080 ∧ t.cpu.integer.exit = none ∧ t.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ t.cpu.integer.reg 10 = s.cpu.integer.reg 10 ∧
      t.cpu.integer.reg 11 = nodeOutputIndex s.cpu.integer ∧ t.cpu.integer.mem = s.cpu.integer.mem := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨a, _, prep, tail, _, _⟩ := n.split
    (inner := fun c : LinuxProcess.Config OS => inDom outputDomain c.cpu.integer) (fun _ h => Or.inl h)
  have plain := contiguous_aligned_process_run (n := 4)
    (outputBinding image) (by decide) (by decide +kernel) prep (by rw [pc]; decide)
  have ready := output_setup pc live link plain
  cases tail with
  | done stop => exact (stop (Or.inr ready.pc)).elim
  | @step _ _ b _ _ next tail =>
    have invoke := ordinary_process_effect image ready.pc (raw := 0x6c030067)
      (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
      (show RV64Mixed.decodeFetched (.ordinary, 0x6c030067) =
        some (.integer (.jalr 0 6 1728)) by decide) (by decide)
      (endState := a.cpu.integer.setPc 0x88080)
      (by simp only [RV64Mixed.execInteger, ready.pc, ready.target, RV64.Lower.setReg_zero]; rfl) next
    have nextPc : b.cpu.integer.pc = 0x88080 := congrArg State.pc invoke
    have outside : ¬ OutputWrapperPC b.cpu.integer := by
      rintro (h | h)
      · exact (by decide : ¬ outputDomain.mem 0x88080) (nextPc ▸ h.1)
      · exact (by decide : (0x88080 : Word) ≠ 0x909c4) (nextPc.symm.trans h)
    have done := tail.final outside
    subst t
    exact ⟨nextPc, by rw [invoke, State.setPc_exit, ready.live],
      by rw [invoke, State.setPc_reg, ready.link], by rw [invoke, State.setPc_reg, ready.sp],
      by rw [invoke, State.setPc_reg, ready.handle], by rw [invoke, State.setPc_reg, ready.index],
      by rw [invoke, State.setPc_mem, ready.mem]⟩

#print axioms output_wrapper_process

def EvalOutputPC (s : State) : Prop := OutputWrapperPC s ∨ EvalContextCallPC s

private theorem node_rank_of_wrapper {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {obj selected transferPC : Word} {count : Nat} {wrapperDomain : Dom}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ ((inDom wrapperDomain (s.cpu.integer.setPc (s.cpu.integer.reg 1)) ∨
      s.cpu.integer.reg 1 = transferPC) ∨ EvalContextCallPC (s.cpu.integer.setPc (s.cpu.integer.reg 1))))
    (context : MicroContextLinked s.cpu.integer (s.cpu.integer.reg 10) obj)
    (slotBytes : ∀ j < 8, s.cpu.integer.mem (0x60dc0 + BitVec.ofNat 64 j) =
       (Person.Orig.elfL.byte (0x60dc0 + BitVec.ofNat 64 j)).getD 0)
    (index : selected.toNat < count)
    (ranks : ∀ i < count, EvalTensorRank s.cpu.integer.mem
      (24 * BitVec.ofNat 64 i + lookupTensorBase (s.cpu.integer.setReg 10 obj)))
    (wrapper : ∀ a, Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom wrapperDomain c.cpu.integer ∨ c.cpu.integer.pc = transferPC) s a →
      a.cpu.integer.pc = 0x88080 ∧ a.cpu.integer.exit = none ∧ a.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧
      a.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ a.cpu.integer.reg 10 = s.cpu.integer.reg 10 ∧
      a.cpu.integer.reg 11 = selected ∧ a.cpu.integer.mem = s.cpu.integer.mem)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => (inDom wrapperDomain c.cpu.integer ∨ c.cpu.integer.pc = transferPC) ∨
        EvalContextCallPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 10) ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨a, _, call, suffix, _, _⟩ := n.split
    (inner := fun c : LinuxProcess.Config OS => (inDom wrapperDomain c.cpu.integer ∨ c.cpu.integer.pc = transferPC)) (fun _ h => Or.inl h)
  obtain ⟨aPc, aLive, aLink, aSP, aCtx, aIndex, aMem⟩ := wrapper _ call
  obtain ⟨b, _, helper, rest, _, _⟩ := suffix.split
    (inner := fun c : LinuxProcess.Config OS => EvalContextCallPC c.cpu.integer) (fun _ h => Or.inr h)
  have aReady : MicroContextLinked a.cpu.integer (a.cpu.integer.reg 10) obj := by
    unfold MicroContextLinked MicroContextVptr at context ⊢
    rwa [aMem, aCtx]
  have method (j : Nat) (hi : j < 8) : a.cpu.integer.mem (0x60dc0 + BitVec.ofNat 64 j) =
      (Person.Orig.elfL.byte (0x60dc0 + BitVec.ofNat 64 j)).getD 0 :=
    (congrFun aMem _).trans (slotBytes j hi)
  have table :
      lookupTensorBase (a.cpu.integer.setReg 10 obj) = lookupTensorBase (s.cpu.integer.setReg 10 obj) := by
    unfold lookupTensorBase lookupContext
    simp only [State.setReg_mem, State.reg_setReg_same _ 10 _ (by decide), aMem]
  have samePC : (a.cpu.integer.setPc (a.cpu.integer.reg 1)).pc =
      (s.cpu.integer.setPc (s.cpu.integer.reg 1)).pc := aLink
  have outsideInner : ¬ EvalContextCallPC (a.cpu.integer.setPc (a.cpu.integer.reg 1)) := by
    intro h
    apply outsideLink
    apply Or.inr
    rcases h with h | h | h
    · exact Or.inl ⟨samePC ▸ h.1, live⟩
    · exact Or.inr (Or.inl (samePC.symm.trans h))
    · unfold EvalLookupPC at h
      rw [samePC] at h
      exact Or.inr (Or.inr h)
  obtain ⟨bPc, rank, bMem, bSP⟩ := context_eval_tensor_rank image aPc aLive (by rwa [aLink])
    outsideInner aReady method (by rwa [aIndex]) (fun i hi => aMem.symm ▸ (table.symm ▸ ranks i hi)) helper
  have bPc' := bPc.trans aLink
  have outside : ¬ ((inDom wrapperDomain b.cpu.integer ∨ b.cpu.integer.pc = transferPC) ∨
      EvalContextCallPC b.cpu.integer) := by
    intro h
    apply outsideLink
    rcases h with (h | h) | (h | h | h)
    · exact Or.inl (Or.inl ⟨bPc' ▸ h.1, live⟩)
    · exact Or.inl (Or.inr (bPc'.symm.trans h))
    · exact Or.inr (Or.inl ⟨bPc' ▸ h.1, live⟩)
    · exact Or.inr (Or.inr (Or.inl (bPc'.symm.trans h)))
    · unfold EvalLookupPC at h
      rw [bPc'] at h
      exact Or.inr (Or.inr (Or.inr h))
  have finish := rest.final outside
  subst t
  exact ⟨bPc', rank, bMem.trans aMem, bSP.trans aSP⟩


/-- The linked GetEvalOutput path loads the output's tensor index, resolves
the virtual context method, and returns the corresponding live rank. -/
theorem node_eval_output_rank {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {obj : Word} {count : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909b4) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ EvalOutputPC (s.cpu.integer.setPc (s.cpu.integer.reg 1)))
    (context : MicroContextLinked s.cpu.integer (s.cpu.integer.reg 10) obj)
    (slotBytes : ∀ j < 8, s.cpu.integer.mem (0x60dc0 + BitVec.ofNat 64 j) =
       (Person.Orig.elfL.byte (0x60dc0 + BitVec.ofNat 64 j)).getD 0)
    (index : (nodeOutputIndex s.cpu.integer).toNat < count)
    (ranks : ∀ i < count, EvalTensorRank s.cpu.integer.mem
      (24 * BitVec.ofNat 64 i + lookupTensorBase (s.cpu.integer.setReg 10 obj)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => EvalOutputPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 10) ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 :=
  node_rank_of_wrapper image live link outsideLink context slotBytes index ranks
    (fun _ path => output_wrapper_process image pc live link path) run

#print axioms node_eval_output_rank

end NodeOutput

section NodeInput
open Person.Program.Caller.Plans Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open NoCompiler.Rel.Gen

private def inputCode : Code := ⟨0x9097c, #[0x0005b583#32, 0x0005a683#32, 0x00062713#32,
  0x00d626b3#32, 0x0016c693#32, 0x00d766b3#32, 0x00069c63#32, 0x20b645b3#32,
  0x0045a583#32, 0x0005c663#32, 0xffff7317#32, 0x6dc30067#32, 0x00000513#32]⟩

private def inputDomain : Dom := [(0x9097c, 44), (0x909ac, 4)]
private def inputCuts : List (Word × Nat) := [(0x909a8, 1), (0x909b0, 1)]
private def badInput : Gen.Replay := .next 0x909ac 0x00000513 (.stop (some 0x909b0))

private def inputTree : Gen.Replay :=
  .next 0x9097c 0x0005b583 (.next 0x90980 0x0005a683 (.next 0x90984 0x00062713
    (.next 0x90988 0x00d626b3 (.next 0x9098c 0x0016c693 (.next 0x90990 0x00d766b3
      (.fork 0x90994 0x00069c63 badInput (.next 0x90998 0x20b645b3
        (.next 0x9099c 0x0045a583 (.fork 0x909a0 0x0005c663 badInput
          (.next 0x909a4 0xffff7317 (.stop (some 0x909a8))))))))))))

private def inputPaths := (play inputCode inputDomain inputCuts 13 0x9097c [] inputTree).getD []

def nodeInputSize (s : State) : Word := loadVal .lw s.mem (loadVal .ld s.mem (s.reg 11))

def nodeInputIndex (s : State) : Word :=
  let base := loadVal .ld s.mem (s.reg 11)
  loadVal .lw s.mem (base + 4 * s.reg 12 + 4)

private def inputArray : Tm := .ld .ld (.mvar 0) (.var 11)
private def inputSizeTerm : Tm := .ld .lw (.mvar 0) inputArray
private def inputIndexTerm : Tm :=
  .ld .lw (.mvar 0) (.rop .add (.rop .add (.rop .mul (.lit 4) (.var 12)) inputArray) (.lit 4))

private def validInputTest : Tm :=
  .br .beq
    (.rop .or (.b2w (.br .blt (.var 12) (.lit 0)))
      (.b2w (.bnot (.br .blt (.var 12) inputSizeTerm)))) (.lit 0)

private def negativeTensor : Tm := .br .blt inputIndexTerm (.lit 0)

private theorem inputPathsChecked :
    inputPaths.all (fun o => o.1.mem == .mvar 0 && Gen.get o.1 1 == .var 1 && Gen.get o.1 2 == .var 2 &&
      ((o.1.pc == some 0x909a8 && Gen.get o.1 11 == inputIndexTerm && Gen.get o.1 6 == .lit 0x879a4 &&
        Gen.get o.1 10 == .var 10) ||
        (o.1.pc == some 0x909b0 && (o.2.contains (validInputTest, false) ||
          o.2.contains (negativeTensor, true))))) = true := by
  decide +kernel

private structure InputSetup (s t : State) : Prop where
  pc : t.pc = 0x909a8
  live : t.exit = none
  mem : t.mem = s.mem
  handle : t.reg 10 = s.reg 10
  index : t.reg 11 = nodeInputIndex s
  link : t.reg 1 = s.reg 1
  sp : t.reg 2 = s.reg 2
  target : t.reg 6 = 0x879a4

private theorem input_index_at_env (s : State) :
    inputIndexTerm.W (Gen.entryEnv (M := mach inputCode) s) = nodeInputIndex s := by
  let base := loadVal .ld s.mem (s.reg 11)
  change loadVal .lw s.mem (4 * s.reg 12 + base + 4) =
    loadVal .lw s.mem (base + 4 * s.reg 12 + 4)
  rw [BitVec.add_comm (4 * s.reg 12) base]

private theorem input_setup {s t : State}
    (pc : s.pc = 0x9097c) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (nonnegative : 0 ≤ (s.reg 12).toInt)
    (within : (s.reg 12).toInt < (nodeInputSize s).toInt)
    (present : 0 ≤ (nodeInputIndex s).toInt)
    (run : Core.Run (ReplaceCtxRV64.stepOf inputCode) (inDom inputDomain) s t) :
    InputSetup s t := by
  let rho := Gen.entryEnv (M := mach inputCode) s
  have a : (s.reg 12).slt 0 = false := by
    have n : ¬ (s.reg 12).toInt < (0 : Word).toInt := by
      change ¬ (s.reg 12).toInt < 0
      omega
    exact Bool.eq_false_iff.mpr (fun h => n (BitVec.slt_iff_toInt_lt.mp h))
  have b : (s.reg 12).slt (nodeInputSize s) = true := BitVec.slt_iff_toInt_lt.mpr within
  have valid : validInputTest.B rho = true := by
    change ((bool64 ((s.reg 12).slt 0) ||| bool64 (!(s.reg 12).slt (nodeInputSize s))) == (0 : Word)) = true
    rw [a, b]
    rfl
  have c : (nodeInputIndex s).slt 0 = false := by
    have n : ¬ (nodeInputIndex s).toInt < (0 : Word).toInt := by
      change ¬ (nodeInputIndex s).toInt < 0
      omega
    exact Bool.eq_false_iff.mpr (fun h => n (BitVec.slt_iff_toInt_lt.mp h))
  have good : negativeTensor.B rho = false := by
    change (inputIndexTerm.W rho).slt 0 = false
    rw [input_index_at_env]
    exact c
  have rep := Gen.entrySide_rep (M := mach inputCode) 1 s 0x9097c pc live trivial
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨u, _, result, _, tail, _⟩ := applyPlan (fun _ _ h => h)
    (full := inputCode) (slice := inputCode) (D := inputDomain) (cuts := inputCuts)
    (entry := 0x9097c) (seed := []) (fuel := 13) (tree := inputTree)
    (by decide +kernel) rep link (by simp [Path.Holds]) n (Post := InputSetup s)
    (fun o member path v represented => by
      have facts := List.all_eq_true.mp inputPathsChecked o member
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at facts
      obtain ⟨⟨⟨mem, ra⟩, sp⟩, fields⟩ := facts
      have m := represented.2.2.2.2.1
      have r10 := represented.2.2.1 10 (by decide)
      have r1 := represented.2.2.1 1 (by decide)
      have r2 := represented.2.2.1 2 (by decide)
      rw [mem] at m
      rw [ra] at r1
      rw [sp] at r2
      rcases fields with ⟨⟨⟨next, index⟩, address⟩, handle⟩ | ⟨_, rejected⟩
      · have r11 := represented.2.2.1 11 (by decide)
        have r6 := represented.2.2.1 6 (by decide)
        rw [handle] at r10
        rw [index] at r11
        rw [address] at r6
        exact ⟨pc_of_output represented next, represented.2.1, m, r10,
          r11.trans (input_index_at_env s), r1, r2, r6⟩
      · rcases rejected with indices | missing
        · exact ((by decide : true ≠ false) (valid.symm.trans (path _ (List.contains_iff_mem.mp indices)))).elim
        · exact ((by decide : false ≠ true) (good.symm.trans (path _ (List.contains_iff_mem.mp missing)))).elim)
  have outside : ¬ inDom inputDomain u :=
    fun h => (by decide : ¬ inputDomain.mem 0x909a8) (result.pc ▸ h.1)
  have final := tail.final outside
  subst t
  exact result

private theorem inputBinding {img : RV64Mixed.Image}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) : bindB img inputCode = true := by
  have left : bindB Person.Orig.imgL inputCode = true := by rw [bindB_eq, Person.Orig.fetchL]; decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Orig.imgL.fetch), left]
    intro k hk
    have checked : (List.range inputCode.words.size).all (fun k =>
      let p := inputCode.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have zones := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm

private def indexes : List Nat := List.range 11 ++ [12]

private theorem inputCoverage (u : State) (active : inDom inputDomain u) (alignedPc : aligned u.pc 4) :
    ∃ i successors, inputCode.instr u.pc = some i ∧
      staticSuccs u.pc .ordinary (.integer i) = some successors ∧ ∀ p ∈ successors, aligned p 4 := by
  let d := (u.pc - inputCode.base).toNat
  have regions : d < 44 ∨ (u.pc - 0x909ac).toNat < 4 := by
    simpa [Shared.Dom.mem, Shared.Region.mem, inputDomain, inputCode, d] using active.1
  have range : d < 44 ∨ (48 ≤ d ∧ d < 52) := by
    rcases regions with h | h
    · exact Or.inl h
    · right
      have eq : u.pc - inputCode.base = (u.pc - 0x909ac) + 48 := by
        calc
          _ = (u.pc - inputCode.base - (48 : Word)) + 48 := (BitVec.sub_add_cancel _ _).symm
          _ = _ := by rw [BitVec.sub_sub]; rfl
      unfold d
      rw [eq, BitVec.toNat_add]
      change 48 ≤ ((u.pc - 0x909ac).toNat + 48) % 2^64 ∧
        ((u.pc - 0x909ac).toNat + 48) % 2^64 < 52
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have multiple : d % 4 = 0 := by
    change u.pc.toNat % 4 = 0 at alignedPc
    unfold d inputCode
    bv_omega
  have k : d / 4 ∈ indexes := by
    simp only [indexes, List.mem_append, List.mem_range, List.mem_singleton]
    omega
  have pc : u.pc = inputCode.base + BitVec.ofNat 64 (4*(d/4)) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero multiple)]
    unfold d
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have checked : indexes.all (alignedCodeRow inputCode) = true := by decide +kernel
  have row := List.all_eq_true.mp checked _ k
  unfold alignedCodeRow at row
  simp only [Id.run] at row
  split at row
  · rename_i i instruction
    split at row
    · rename_i succ pcs
      exact ⟨i, succ, pc.symm ▸ instruction, pc.symm ▸ pcs,
        fun p h => of_decide_eq_true (List.all_eq_true.mp row p h)⟩
    · contradiction
  · contradiction

private def InputWrapperPC (s : State) : Prop := inDom inputDomain s ∨ s.pc = 0x909a8

private theorem input_wrapper_process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x9097c) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (nonnegative : 0 ≤ (s.cpu.integer.reg 12).toInt)
    (within : (s.cpu.integer.reg 12).toInt < (nodeInputSize s.cpu.integer).toInt)
    (present : 0 ≤ (nodeInputIndex s.cpu.integer).toInt)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => InputWrapperPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x88080 ∧ t.cpu.integer.exit = none ∧ t.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ t.cpu.integer.reg 10 = s.cpu.integer.reg 10 ∧
      t.cpu.integer.reg 11 = nodeInputIndex s.cpu.integer ∧ t.cpu.integer.mem = s.cpu.integer.mem := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨a, _, prep, tail, _, _⟩ := n.split
    (inner := fun c : LinuxProcess.Config OS => inDom inputDomain c.cpu.integer) (fun _ h => Or.inl h)
  have plain := bound_aligned_process_run (inputBinding image) inputCoverage prep (by rw [pc]; decide)
  have ready := input_setup pc live link nonnegative within present plain
  cases tail with
  | done stop => exact (stop (Or.inr ready.pc)).elim
  | @step _ _ b _ _ next tail =>
    have invoke := ordinary_process_effect image ready.pc (raw := 0x6dc30067)
      (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
      (show RV64Mixed.decodeFetched (.ordinary, 0x6dc30067) =
        some (.integer (.jalr 0 6 1756)) by decide) (by decide)
      (endState := a.cpu.integer.setPc 0x88080)
      (by simp only [RV64Mixed.execInteger, ready.pc, ready.target, RV64.Lower.setReg_zero]; rfl) next
    have nextPc : b.cpu.integer.pc = 0x88080 := congrArg State.pc invoke
    have outside : ¬ InputWrapperPC b.cpu.integer := by
      rintro (h | h)
      · exact (by decide : ¬ inputDomain.mem 0x88080) (nextPc ▸ h.1)
      · exact (by decide : (0x88080 : Word) ≠ 0x909a8) (nextPc.symm.trans h)
    have done := tail.final outside
    subst t
    exact ⟨nextPc, by rw [invoke, State.setPc_exit, ready.live],
      by rw [invoke, State.setPc_reg, ready.link], by rw [invoke, State.setPc_reg, ready.sp],
      by rw [invoke, State.setPc_reg, ready.handle], by rw [invoke, State.setPc_reg, ready.index],
      by rw [invoke, State.setPc_mem, ready.mem]⟩

#print axioms input_wrapper_process

def EvalInputPC (s : State) : Prop := InputWrapperPC s ∨ EvalContextCallPC s

/-- The linked GetEvalInput path loads the input's tensor index, resolves
the virtual context method, and returns the corresponding live rank. -/
theorem node_eval_input_rank {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {obj : Word} {count : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x9097c) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ EvalInputPC (s.cpu.integer.setPc (s.cpu.integer.reg 1)))
    (context : MicroContextLinked s.cpu.integer (s.cpu.integer.reg 10) obj)
    (slotBytes : ∀ j < 8, s.cpu.integer.mem (0x60dc0 + BitVec.ofNat 64 j) =
       (Person.Orig.elfL.byte (0x60dc0 + BitVec.ofNat 64 j)).getD 0)
    (nonnegative : 0 ≤ (s.cpu.integer.reg 12).toInt)
    (within : (s.cpu.integer.reg 12).toInt < (nodeInputSize s.cpu.integer).toInt)
    (present : 0 ≤ (nodeInputIndex s.cpu.integer).toInt)
    (index : (nodeInputIndex s.cpu.integer).toNat < count)
    (ranks : ∀ i < count, EvalTensorRank s.cpu.integer.mem
      (24 * BitVec.ofNat 64 i + lookupTensorBase (s.cpu.integer.setReg 10 obj)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => EvalInputPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 10) ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 :=
  node_rank_of_wrapper image live link outsideLink context slotBytes index ranks
    (fun _ path => input_wrapper_process image pc live link nonnegative within present path) run

#print axioms node_eval_input_rank

end NodeInput

theorem EvalTensorRank.transport {initial final : Mem} {tensor : Word}
    (rank : EvalTensorRank initial tensor)
    (pointer : ∀ i < 8, final (tensor + 8 + BitVec.ofNat 64 i) =
      initial (tensor + 8 + BitVec.ofNat 64 i))
    (header : ∀ i < 4, let dims := loadVal .ld initial (tensor + 8)
      final (dims + BitVec.ofNat 64 i) = initial (dims + BitVec.ofNat 64 i)) :
    EvalTensorRank final tensor := by
  have retained : loadVal .ld final (tensor + 8) = loadVal .ld initial (tensor + 8) :=
    loadVal_congr .ld (readLE_congr pointer)
  have count : loadVal .lw final (loadVal .ld initial (tensor + 8)) =
      loadVal .lw initial (loadVal .ld initial (tensor + 8)) :=
    loadVal_congr .lw (readLE_congr header)
  unfold EvalTensorRank at rank ⊢
  rwa [retained, count]

theorem rank_of_model {memory image : Mem} {tensor : Word} {k : Nat}
    (boundImage : image = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      image = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (index : k < 89)
    (pointer : loadVal .ld memory (tensor + 8) = shapeAt image (tensorAt image k))
    (header : ∀ i < 4, let dims := shapeAt image (tensorAt image k)
      memory (dims + BitVec.ofNat 64 i) = image (dims + BitVec.ofNat 64 i)) :
    EvalTensorRank memory tensor := by
  have count : loadVal .lw memory (shapeAt image (tensorAt image k)) =
      loadVal .lw image (shapeAt image (tensorAt image k)) :=
    loadVal_congr .lw (readLE_congr header)
  unfold EvalTensorRank
  rw [pointer, count]
  exact (ranked boundImage index).2.2

/-- Installing the selected dimensions on an actual eval record establishes
the same live rank invariant used by ConvEval and writable tensor copies. -/
theorem install_model_rank {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {elfMem : Mem} {k : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (boundImage : elfMem = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      elfMem = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (pc : s.cpu.integer.pc = 0x875e0) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (empty : s.cpu.integer.reg 9 = 0x60b60) (threshold : s.cpu.integer.reg 24 = 5)
    (index : k < 89) (descriptor : s.cpu.integer.reg 26 = tensorAt elfMem k)
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c → s.cpu.integer.mem a = elfMem a)
    (separate : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c →
      8 ≤ (a - (s.cpu.integer.reg 21 - 8)).toNat)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => InstallDimsPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x87490 ∧
      EvalTensorRank t.cpu.integer.mem (s.cpu.integer.reg 21 - 16) := by
  obtain ⟨exit, pointer, frame⟩ :=
    install_model_dims image boundImage pc live link empty threshold index descriptor readonly run
  have dimsField : s.cpu.integer.reg 21 - 16 + 8 = s.cpu.integer.reg 21 - 8 := by bv_omega
  refine ⟨exit, rank_of_model (memory := t.cpu.integer.mem) (tensor := s.cpu.integer.reg 21 - 16)
    boundImage index ?_ ?_⟩
  · exact (congrArg (loadVal .ld t.cpu.integer.mem) dimsField).trans pointer
  · intro i hi
    let dims := shapeAt elfMem (tensorAt elfMem k)
    obtain ⟨low, high, _⟩ := ranked boundImage index
    change 0x10000 ≤ dims.toNat at low
    change dims.toNat + 4 ≤ 0x8241c at high
    have small : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have sum : (dims + BitVec.ofNat 64 i).toNat = dims.toNat + i := by
      rw [BitVec.toNat_add, small, Nat.mod_eq_of_lt (by omega)]
    let x := dims + BitVec.ofNat 64 i
    have lo : 0x10000 ≤ x.toNat := by dsimp only [x]; rw [sum]; omega
    have hi' : x.toNat < 0x8241c := by dsimp only [x]; rw [sum]; omega
    exact (frame x (separate x lo hi')).trans (readonly x lo hi')

#print axioms install_model_rank

open Person.Fast.PersonFullUse in
/-- A linked allocator iteration publishes the live eval rank. The input
index comes from the allocator loop, and the descriptor value itself is
derived from the runtime selection and carried through conversion. -/
theorem allocator_iteration_rank {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s selected beforeInstall t : LinuxProcess.Config OS} {elfMem : Mem} {k : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (boundImage : elfMem = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      elfMem = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (index : k < 89)
    (pc : s.cpu.integer.pc = 0x874fc) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (vector : s.cpu.integer.reg 10 = tensors s.cpu.integer.mem)
    (offset : s.cpu.integer.reg 25 &&& s.cpu.integer.reg 23 = BitVec.ofNat 64 (4*k))
    (selection : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom descriptorDomain c.cpu.integer) s selected)
    (conversion : Core.Steps (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => AllocatorTypePC c.cpu.integer) selected beforeInstall)
    (installPc : beforeInstall.cpu.integer.pc = 0x875e0)
    (installLive : beforeInstall.cpu.integer.exit = none)
    (installLink : aligned (beforeInstall.cpu.integer.reg 1) 4)
    (empty : beforeInstall.cpu.integer.reg 9 = 0x60b60)
    (threshold : beforeInstall.cpu.integer.reg 24 = 5)
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c →
      s.cpu.integer.mem a = elfMem a ∧ beforeInstall.cpu.integer.mem a = elfMem a)
    (separate : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c →
      8 ≤ (a - (beforeInstall.cpu.integer.reg 21 - 8)).toNat)
    (install : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => InstallDimsPC c.cpu.integer) beforeInstall t) :
    t.cpu.integer.pc = 0x87490 ∧
      EvalTensorRank t.cpu.integer.mem (selected.cpu.integer.reg 21 - 16) := by
  obtain ⟨_, _, chosen, _⟩ := select_tensor_descriptor image pc live link vector offset selection
  obtain ⟨_, actual⟩ := tensor_at_live boundImage index (fun a lo hi => (readonly a lo hi).1)
  obtain ⟨slot, carried⟩ := descriptor_survives_conversion image conversion
  have output := install_model_rank image boundImage installPc installLive installLink empty threshold index
    (carried.trans (chosen.trans actual)) (fun a lo hi => (readonly a lo hi).2) separate install
  rw [slot] at output
  exact output

#print axioms allocator_iteration_rank


#print axioms length_of_model_shape

#print axioms ranked

end Person.Program.Tensor.Shape
