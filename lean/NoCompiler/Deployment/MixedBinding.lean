import NoCompiler.Deployment.Binding
import NoCompiler.Rel.RV64Mixed

namespace NoCompiler.Deployment
open NoCompiler.Rel.RV64Mixed in
/-- Bind a mixed-width image's bytes to their executable ELF mappings. -/
def mixedCodeCheck (elf : Elf) (image : Image) : Bool :=
  decide (aligned image.base 2) &&
  (List.range image.bytes.size).all fun i =>
    let addr := image.base + BitVec.ofNat 64 i
    elf.executable addr && (elf.byte addr == image.bytes[i]?)

theorem mixedCodeCheck_loaded {elf : Elf} {image : NoCompiler.Rel.RV64Mixed.Image}
    (ok : mixedCodeCheck elf image = true) (other : Word → Byte) {i : Nat}
    (inside : i < image.bytes.size) :
    elf.executable (image.base + BitVec.ofNat 64 i) = true ∧
    elf.overlay other (image.base + BitVec.ofNat 64 i) = image.bytes[i] := by
  simp only [mixedCodeCheck, Bool.and_eq_true] at ok
  have item := List.all_eq_true.mp ok.2 i (List.mem_range.mpr inside)
  simp only [Bool.and_eq_true] at item
  obtain ⟨exec, byte⟩ := item
  refine ⟨exec, ?_⟩
  unfold Elf.overlay
  rw [beq_iff_eq.mp byte, Array.getElem?_eq_getElem inside]
  rfl

end NoCompiler.Deployment
