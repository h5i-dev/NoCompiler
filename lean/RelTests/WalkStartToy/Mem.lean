import RelTests.WalkStartToyBytes
import NoCompiler.Deployment.Binding
/-!
The two processes' initial memories differ only in `f`'s code bytes (0x11120, 28 bytes): the two
executables have the same single `PT_LOAD` and the same file bytes outside `f`.
-/
set_option maxRecDepth 100000
namespace RelTests.WalkStartToy
open NoCompiler NoCompiler.Deployment

/-- `f`'s code bytes. -/
def R : Region := ⟨0x11120#64, 28⟩

def segT : Segment := ⟨0x11000, 0, 0x148, 0x148, 5⟩

theorem orig_segs : orig.segments = [segT] := by rfl
theorem cand_segs : cand.segments = [segT] := by rfl
theorem orig_page : orig.page = linux4K := by rfl
theorem cand_page : cand.page = linux4K := by rfl
theorem orig_bytes : orig.bytes = origBytes := by rfl
theorem cand_bytes : cand.bytes = candBytes := by rfl

theorem file_same : ∀ o < 0x1000, ¬ (0x120 ≤ o ∧ o < 0x13c) →
    origBytes.data[o]? = candBytes.data[o]? := by decide +kernel

theorem byte_same (x : Word) (hx : ¬ R.mem x) : orig.byte x = cand.byte x := by
  unfold Elf.byte Elf.segmentAt
  rw [orig_segs, cand_segs, orig_page, cand_page, orig_bytes, cand_bytes]
  by_cases h : segT.pagesContain linux4K x.toNat = true
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.find?, h]
    have hc := h
    simp only [Segment.pagesContain, Segment.pageStart, Segment.pageEnd, Segment.endAddress, segT,
      linux4K, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub] at hc
    replace hc := of_decide_eq_true hc
    have hlt : x.toNat - 0x11000 < 0x1000 := by omega
    have hout : ¬ (0x120 ≤ x.toNat - 0x11000 ∧ x.toNat - 0x11000 < 0x13c) := by
      intro ⟨h1, h2⟩
      apply hx
      have le : (0x11120#64 : Word) ≤ x := by rw [BitVec.le_def]; simp; omega
      simp only [R, Region.mem]
      rw [BitVec.toNat_sub_of_le le]
      have : (0x11120#64 : Word).toNat = 0x11120 := rfl
      omega
    have hoff : segT.fileOffset - segT.address % linux4K.size + (x.toNat - segT.pageStart linux4K) =
        x.toNat - 0x11000 := by
      simp only [segT, linux4K, Segment.pageStart, Nat.reduceMod, Nat.reduceSub]; omega
    simp only [hoff, file_same _ hlt hout]
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.find?]
    simp only [Bool.not_eq_true] at h
    simp [h]

theorem mem_same (other : Word → Byte) (x : Word) (hx : ¬ R.mem x) :
    orig.overlay other x = cand.overlay other x := by
  simp only [Elf.overlay, byte_same x hx]

end RelTests.WalkStartToy
