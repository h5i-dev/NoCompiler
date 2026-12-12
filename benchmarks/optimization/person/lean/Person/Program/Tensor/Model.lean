import Person.Program.Replacement.HotImage
import Person.Program.Runtime.Memcpy.ShapeCalls

/-! # The tensors as the runtime reads them

Both images' bytes as memory (`imageMem`), the FlatBuffers model's tensors, shapes and types as the
runtime decodes them (offsets replaced by absolute addresses), and `GetEvalTensor`'s lookup
(`eval_tensor_lookup`, `eval_tensor_process`). -/

namespace Person.Program.Tensor.Shape
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Deployment.RV64.Elf
open NoCompiler.Deployment
open NoCompiler.Deployment.RV64 NoCompiler.ISA.RV64.Rel.MixedBlock
set_option maxRecDepth 12000
set_option maxHeartbeats 400000

private noncomputable def fileL (i : Nat) : Option UInt8 :=
  if i < Person.Program.Original.origSize then getP 17 Person.Program.Original.origTree i else none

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

private theorem imageMemL (a : Word) : (Person.Program.Original.elfL.byte a).getD 0 =
    imageMem Person.Program.Original.elfL fileL a := by
  have file (i : Nat) : Person.Program.Original.elfL.bytes.data[i]? = fileL i := treeBytes_get _ _ _ _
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

def valid (m : Mem) : Bool :=
  loadVal .lwu m (tensors m) == 89 &&
    (List.range 89).all fun k =>
      let p := shapeAt m (tensorAt m k)
      decide (0x10000 ≤ p.toNat ∧ p.toNat + 4 ≤ 0x8241c ∧ (loadVal .lw m p).toNat ≤ 4)

private theorem checkedL : valid (imageMem Person.Program.Original.elfL fileL) = true := by decide +kernel
private theorem checkedR : valid (imageMem Person.ConvHot.elfP fileR) = true := by decide +kernel

theorem ranked {m : Mem}
    (image : m = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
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

private theorem typesL : typesOk (imageMem Person.Program.Original.elfL fileL) = true := by decide +kernel
private theorem typesR : typesOk (imageMem Person.ConvHot.elfP fileR) = true := by decide +kernel

/-- The actual model uses only the two checked conversion paths, int32 and int8. -/
theorem type_of_model {m : Mem}
    (image : m = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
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

private theorem checkedReadsL : safeReads (imageMem Person.Program.Original.elfL fileL) = true := by decide +kernel
private theorem checkedReadsR : safeReads (imageMem Person.ConvHot.elfP fileR) = true := by decide +kernel

/-- The actual pointer decoder may read runtime memory, since the
certificate bounds each byte used by the descriptor lookup in readonly
ELF pages. This lifts the static tensor shape fact to a live mapping. -/
theorem shape_at_live {image : Mem} {runtime : Mem} {k : Nat}
    (boundImage : image = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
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
    (boundImage : image = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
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
    (boundImage : image = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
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
  exact Person.Program.Runtime.Memcpy.shape_length_fits prepared pointer exactRank ptrFrame rankFrame
    (Nat.le_trans (ranked boundImage index).2.2 (by decide)) size

theorem bound_instruction {img : NoCompiler.ISA.RV64.Mixed.Image} {pc : Word} {raw : BitVec 32}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (source : Person.Program.Original.imgL.fetch pc = some (.ordinary, raw))
    (conv : ¬ Person.ConvHot.Dc.mem pc) (requant : ¬ Person.ConvHot.Dq.mem pc) :
    img.fetch pc = some (.ordinary, raw) := by
  rcases image with rfl | rfl
  · exact source
  · exact (Person.ConvHot.hfetch _ conv requant).symm.trans source

/-- The allocator stores the selected dims pointer in the exact linked
TfLiteEvalTensor field. The other tensor fields and previously allocated
objects are subject to the eight-byte frame. -/
theorem publish_dims {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x8748c)
    (edge : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    t.cpu.integer.pc = 0x87490 ∧
      loadVal .ld t.cpu.integer.mem (s.cpu.integer.reg 21 - 8) = s.cpu.integer.reg 10 ∧
      (∀ x, 8 ≤ (x - (s.cpu.integer.reg 21 - 8)).toNat →
        t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  have fetched : img.fetch s.cpu.integer.pc = some (.ordinary, 0xfeaabc23) := by
    rw [pc]
    exact bound_instruction image (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
  have safe : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [fetched]
    decide
  have hardware := (NoCompiler.Deployment.Linux.hardware_projection safe edge).1
  have effects := execInteger_of_bound fetched
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0xfeaabc23) =
      some (.integer (.store .sd 21 10 (-8))) by decide) hardware
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec] at effects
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

private theorem tensorLookupBound {img : NoCompiler.ISA.RV64.Mixed.Image}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) :
    checked img.fetch 0x89700 tensorLookup = true := by
  have source : checked Person.Program.Original.imgL.fetch 0x89700 tensorLookup = true := by
    rw [Person.Program.Original.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact source
  · rw [checked_congr (g := Person.Program.Original.imgL.fetch), source]
    intro row member
    have all : tensorLookup.all (fun r =>
      decide (¬ Person.ConvHot.Dc.mem r.pc ∧ ¬ Person.ConvHot.Dq.mem r.pc)) = true := by decide
    have outside := of_decide_eq_true (List.all_eq_true.mp all row member)
    exact (Person.ConvHot.hfetch _ outside.1 outside.2).symm

/-- The exact runtime lookup in the checked context vtable uses the
16-byte subgraph descriptor and 24-byte eval tensor records. -/
theorem eval_tensor_lookup_effect {img : NoCompiler.ISA.RV64.Mixed.Image} {P : NoCompiler.Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0x896e0) (live : s.integer.exit = none)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (fun u => u.integer.pc ∈ tensorLookup.map Row.pc) s t) :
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

theorem eval_tensor_lookup {img : NoCompiler.ISA.RV64.Mixed.Image} {P : NoCompiler.Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0x896e0) (live : s.integer.exit = none)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (fun u => u.integer.pc ∈ tensorLookup.map Row.pc) s t) :
    t.integer.pc = 0x89700 ∧ t.integer.reg 10 = 24 * s.integer.reg 11 + lookupTensorBase s.integer ∧
      t.integer.mem = s.integer.mem := by
  obtain ⟨done, a0, mem, _, _, _⟩ := eval_tensor_lookup_effect image pc live run
  exact ⟨done, a0, mem⟩

def EvalLookupPC (s : State) : Prop := s.pc ∈ tensorLookup.map Row.pc ∨ s.pc = 0x89700

private theorem tensor_lookup_no_ecall {img : NoCompiler.ISA.RV64.Mixed.Image} {p : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (inside : p ∈ tensorLookup.map Row.pc) : img.fetch p ≠ some (.ordinary, 0x73) := by
  obtain ⟨row, member, eq⟩ := List.mem_map.mp inside
  have valid : tensorLookup.all (fun r =>
    fetchG Person.Program.Original.getL 0x8341c r.pc != some (.ordinary, 0x00000073)) = true := by decide +kernel
  have outside : tensorLookup.all (fun r =>
    decide (¬ Person.ConvHot.Dc.mem r.pc ∧ ¬ Person.ConvHot.Dq.mem r.pc)) = true := by decide
  have source : Person.Program.Original.imgL.fetch row.pc ≠ some (.ordinary, 0x73) := by
    rw [Person.Program.Original.fetchL]
    exact bne_iff_ne.mp (List.all_eq_true.mp valid row member)
  rw [← eq]
  rcases image with rfl | rfl
  · exact source
  · have zone := of_decide_eq_true (List.all_eq_true.mp outside row member)
    exact fun impossible => source ((Person.ConvHot.hfetch _ zone.1 zone.2).trans impossible)

private theorem tensor_lookup_process_prefix {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => c.cpu.integer.pc ∈ tensorLookup.map Row.pc) s t) :
    Core.Run (NoCompiler.ISA.RV64.Mixed.Step img Perm.top) (fun c => c.integer.pc ∈ tensorLookup.map Row.pc) s.cpu t.cpu := by
  induction run with
  | done stop => exact .done stop
  | step active one _ ih =>
    exact .step active (NoCompiler.Deployment.Linux.hardware_projection (tensor_lookup_no_ecall image active) one).1 ih

/-- The live GetEvalTensor call obtains the rank-bearing runtime record and
returns it to the actual caller without modifying the memory. -/
theorem eval_tensor_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x896e0) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ EvalLookupPC (s.cpu.integer.setPc (s.cpu.integer.reg 1)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => EvalLookupPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧
      t.cpu.integer.reg 10 = 24 * s.cpu.integer.reg 11 + lookupTensorBase s.cpu.integer ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      t.cpu.integer.exit = none := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨u, _, body, tail, _, _⟩ := n.split
    (inner := fun c : NoCompiler.Deployment.Linux.Config OS => c.cpu.integer.pc ∈ tensorLookup.map Row.pc)
    (fun _ h => Or.inl h)
  obtain ⟨atReturn, obj, mem, linkReg, sp, alive⟩ :=
    eval_tensor_lookup_effect image entry live (tensor_lookup_process_prefix image body)
  cases tail with
  | done outside => exact (outside (Or.inr atReturn)).elim
  | @step n _ v _ _ one rest =>
    have effect := Person.Program.Tensor.EvalFrame.ordinary_process_effect image atReturn (raw := 0x00008067)
      (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
      (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00008067) =
        some (.integer (.jalr 0 1 0)) by decide) (by decide)
      (endState := u.cpu.integer.setPc (s.cpu.integer.reg 1))
      (by
        simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.Lowering.setReg_zero, linkReg]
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

private theorem vectorReadsL : vectorReadsOk (imageMem Person.Program.Original.elfL fileL) = true := by decide +kernel
private theorem vectorReadsR : vectorReadsOk (imageMem Person.ConvHot.elfP fileR) = true := by decide +kernel

/-- FlatBuffers vector lookup for each checked model tensor uses only the
readonly ELF byte mapping. -/
theorem tensor_at_live {image runtime : Mem} {k : Nat}
    (boundImage : image = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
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

end Person.Program.Tensor.Shape
