import Person.Conv.FastPath.Reorder.Image
import Person.Requant.InPlace
import Person.Generated.HotPatch.Elf
import Person.Conv.Guard.ImageCode
import NoCompiler.ISA.RV64.Rel.Replacement.Context
import NoCompiler.Deployment.RV64.OutOfPlace.Basic
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# ConvPerChannel's hot region: the two codes over `Drc`, bound in the images

The region statement (`RegionEqVZ cL cR Drc …`) runs each side's fixed-width code over the whole
run domain `Drc` (the entry word, the new segment, the original's body, requant). Each code is one
`Code` (a base and words), so a code spanning places far apart holds holes: words that decode to
nothing (`0`), where `instr` is `none` and `bindB` checks nothing.

* left, `cLc`: the original's words from `0x8d3e8` through requant (`Person.ConvReorder.cL`), bound
  in the hot patch's left image (the original with the rewritten header);
* right, `cRc`: the entry jump at `0x8d3e8`, holes up to requant, then `cRI` (requant's original
  words, holes, the new segment), bound in the hot patch's right image (requant still the
  original's: the fast requant replaces it in a second refinement).

Each agrees with the reorder certificate's code on that code's domain (`hagL`, `hagR`), and no
word of either is `ecall` (from the binding).
-/
set_option maxRecDepth 100000

namespace Person.Conv.Code
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Generated.HotPatch.Elf (imgL imgR Drc fetchL fetchR candBytes)

/-! ## Binding a code piece by piece -/

/-- Two codes back to back are bound when each is. -/
theorem bindB_append {img : NoCompiler.ISA.RV64.Mixed.Image} {b : Word} {A B : Array (BitVec 32)}
    {b' : Word} (hb : b' = b + BitVec.ofNat 64 (4 * A.size))
    (hA : bindB img ⟨b, A⟩ = true) (hB : bindB img ⟨b', B⟩ = true) :
    bindB img ⟨b, A ++ B⟩ = true := by
  subst hb
  unfold bindB at *
  simp only [List.all_eq_true, List.mem_range, Array.size_append] at *
  intro k hk
  by_cases h : k < A.size
  · have := hA k h
    rwa [Array.getElem?_append_left h]
  · have hk' : k - A.size < B.size := by omega
    have := hB (k - A.size) hk'
    rw [Array.getElem?_append_right (by omega)]
    rwa [show b + BitVec.ofNat 64 (4 * A.size) + BitVec.ofNat 64 (4 * (k - A.size)) =
      b + BitVec.ofNat 64 (4 * k) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at this

theorem decode_zero : decode 0#32 = none := by decide

/-- Holes are bound in any image. -/
theorem bindB_zeros (img : NoCompiler.ISA.RV64.Mixed.Image) (b : Word) (n : Nat) :
    bindB img ⟨b, Array.replicate n 0#32⟩ = true := by
  unfold bindB
  simp only [List.all_eq_true, List.mem_range, Array.size_replicate]
  intro k hk
  rw [Array.getElem?_replicate, if_pos hk]
  simp [decode_zero]

/-! ## The left code -/

abbrev cLc : Code := Person.ConvReorder.cL

theorem bindL : bindB imgL cLc = true := by
  rw [bindB_eq, fetchL]; decide +kernel

/-! ## The right code -/

/-- The entry jump `j 0x10e000` at `0x8d3e8`. -/
def jumpW : BitVec 32 := 0x4198006f#32

abbrev cRc : Code :=
  ⟨0x8d3e8#64, #[jumpW] ++ Array.replicate 514 0#32 ++ Person.ConvReorder.cRI.words⟩

theorem cRI_words : Person.ConvReorder.cRI.words =
    Person.RqFastL4.codeL.words ++ Array.replicate 131296 0#32 ++ Person.ConvGuard.codeI.words :=
  rfl

theorem bindJ : bindB imgR ⟨0x8d3e8#64, #[jumpW]⟩ = true := by
  rw [bindB_eq, fetchR]; decide +kernel

/-- The new segment's bytes alone (the image's reader without the file tree). -/
def getS (j : Nat) : Option Byte :=
  if 0x8abe4 ≤ j ∧ j < 0x8abe4 + 0x624 then (candBytes[j - 0x8abe4]?).map toByte else none

theorem codeI_size : Person.ConvGuard.codeI.words.size = 393 := by decide

theorem bindI : bindB imgR Person.ConvGuard.codeI = true := by
  rw [bindB_eq, fetchR, bindF_congr (g := fetchG getS 0x8341c) fun k hk => ?_]
  · native_decide
  · apply fetchG_congr
    intro i _
    rw [codeI_size] at hk
    have : (Person.ConvGuard.codeI.base + BitVec.ofNat 64 (4 * k) - 0x8341c).toNat =
        0x8abe4 + 4 * k := by
      show (0x10e000#64 + BitVec.ofNat 64 (4 * k) - 0x8341c).toNat = _
      bv_omega
    show Person.Generated.HotPatch.Elf.getR _ = getS _
    unfold Person.Generated.HotPatch.Elf.getR getS
    rw [this]
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases h2 : 0x8abe4 + 4 * k + i < 0x8abe4 + 1572
    · rw [if_pos h2, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg h2, if_neg (by omega)]

theorem rqL_size : Person.RqFastL4.codeL.words.size = 35 := by decide

theorem rqL_base : Person.RqFastL4.codeL.base = 0x8dbf4#64 := rfl

theorem codeI_base : Person.ConvGuard.codeI.base = 0x10e000#64 := rfl

theorem bindR : bindB imgR cRc = true := by
  have h1 : bindB imgR ⟨0x8d3e8#64, #[jumpW] ++ Array.replicate 514 0#32⟩ = true :=
    bindB_append (b' := 0x8d3ec#64) (by decide) bindJ (bindB_zeros _ _ _)
  have hq : bindB imgR ⟨0x8dbf4#64, Person.RqFastL4.codeL.words⟩ = true := by
    have : bindB imgR Person.RqFastL4.codeL = true := by
      rw [bindB_eq, Person.Generated.HotPatch.Elf.fetchR]; decide +kernel
    rw [show Person.RqFastL4.codeL = ⟨0x8dbf4#64, Person.RqFastL4.codeL.words⟩ from rfl] at this
    exact this
  have hi : bindB imgR ⟨0x10e000#64, Person.ConvGuard.codeI.words⟩ = true := bindI
  have h2 : bindB imgR ⟨0x8dbf4#64, Person.RqFastL4.codeL.words ++ Array.replicate 131296 0#32⟩ =
      true :=
    bindB_append (b' := 0x8dc80#64) (by rw [rqL_size]; decide) hq (bindB_zeros _ _ _)
  have h3 : bindB imgR ⟨0x8dbf4#64, Person.ConvReorder.cRI.words⟩ = true := by
    rw [cRI_words]
    exact bindB_append (b' := 0x10e000#64)
      (by rw [Array.size_append, rqL_size, Array.size_replicate]; decide) h2 hi
  exact bindB_append (b' := 0x8dbf4#64)
    (by rw [Array.size_append, Array.size_replicate]; decide) h1 h3

/-! ## Agreement with the reorder certificate's codes, and no `ecall` -/

/-- `c` and `c'` hold the same instruction at every byte of `D`. -/
def instrEqDomB (c c' : Code) (D : Dom) : Bool :=
  D.all fun r => (List.range r.2).all fun k =>
    c.instr (r.1 + BitVec.ofNat 64 k) == c'.instr (r.1 + BitVec.ofNat 64 k)

theorem instrEqDom_sound {c c' : Code} {D : Dom} (h : instrEqDomB c c' D = true) :
    ∀ s, inDom D s → c.instr s.pc = c'.instr s.pc := by
  intro s ⟨hm, _⟩
  obtain ⟨r, hr, hrx⟩ := List.any_eq_true.mp hm
  have hk : (s.pc - r.1).toNat < r.2 := by simpa using hrx
  have := List.all_eq_true.mp (List.all_eq_true.mp h r hr) _ (List.mem_range.mpr hk)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, beq_iff_eq] at this
  rwa [show r.1 + (s.pc - r.1) = s.pc by bv_omega] at this

theorem hagL : ∀ u, inDom Person.ConvReorder.DL u →
    inDom Drc u ∧ Person.ConvReorder.cL.instr u.pc = cLc.instr u.pc :=
  fun u hu => ⟨domSubAll_sound (by native_decide) u hu, rfl⟩

theorem hagR : ∀ u, inDom Person.ConvReorder.DRI u →
    inDom Drc u ∧ Person.ConvReorder.cRI.instr u.pc = cRc.instr u.pc :=
  fun u hu => ⟨domSubAll_sound (by native_decide) u hu, instrEqDom_sound (by native_decide) u hu⟩

theorem hneL : ∀ u, inDom Drc u → cLc.instr u.pc ≠ some .ecall := noEcall_bindB bindL Drc

theorem hneR : ∀ u, inDom Drc u → cRc.instr u.pc ≠ some .ecall := noEcall_bindB bindR Drc

/-! ## The guard-false path's bindings (`guardFalseM_of`) in the hot patch's images -/

theorem bindA : bindB imgL Person.ConvGuard.codeA = true := by
  rw [bindB_eq, fetchL]; decide +kernel

theorem bindJump : NoCompiler.Deployment.RV64.OutOfPlace.Zone.bindJumpB imgR 0x8d3e8#64
    Person.ConvGuard.eI = true := by
  rw [NoCompiler.Deployment.RV64.OutOfPlace.Zone.bindJumpB_eq, fetchR]; decide +kernel

end Person.Conv.Code
