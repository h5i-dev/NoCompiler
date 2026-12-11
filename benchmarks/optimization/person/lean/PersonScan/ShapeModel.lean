import Person.ConvHotImg
import PersonScan.MemcpyWordcopy

namespace PersonScan.ShapeModel

open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.ReplaceMixedElf
open NoCompiler.Deployment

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

/-- A runtime tensor pointing into either checked model has a bounded copy
length, provided its dimension header remains byte-for-byte intact. -/
theorem length_of_model_shape {image : Mem} {s t : State} {k offset : Nat}
    (boundImage : image = (fun a => (Person.Orig.elfL.byte a).getD 0) ∨
      image = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (index : k < 89) (size : offset ≤ 192)
    (prepared : CallerProvenance.ShapeMemcpyEntry s t)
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
  exact MemcpyWordcopy.shape_length_fits prepared pointer exactRank ptrFrame rankFrame
    (Nat.le_trans (ranked boundImage index).2.2 (by decide)) size

#print axioms length_of_model_shape

#print axioms ranked

end PersonScan.ShapeModel
