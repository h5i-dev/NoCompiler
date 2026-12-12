import Person.Requant.Image
import Person.Conv.Guard.ImageCode
import Person.Program.Replacement.Hot
import Person.Requant.Shared
import NoCompiler.Deployment.RV64.OutOfPlace.Basic
import NoCompiler.Deployment.RV64.Elf.NewSegment
import NoCompiler.Deployment.RV64.Elf.Multi
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# ConvHot: the patched file and its image

person-orig (`Person.Program.Original`) with
- program header 9 (`PT_NOTE`, file offset `0x238`) rewritten as the new segment's `PT_LOAD`;
- requant's 140 bytes at `0x8dbf4` (file offset `0x7cbf4`) replaced by the fast candidate
  (`Person.L4Fast.candBytes`, as in `Person.Requant.Image`);
- ConvPerChannel's first instruction at `0x8d3e8` (file offset `0x7c3e8`) replaced by
  `j 0x10e000`;
- the new segment appended at file offset `0xf5000`, mapped at `0x10e000`: the patch, the guard,
  the body, `nc_pair_dot` and the trampoline (`Person.ConvGuard.codeI`, `0x624` bytes).

This is `conv/scripts/image.py` over the tool's `cand.elf` (`verify … --stack-zone 2400 --no-build`):
the same 1,005,092 bytes. The image is `.text` then the new segment (`joinImage`), as in the
tool's new-segment template (`l4gen/ElfNewSeg.lean.in`). The left image is the original's text
(`Person.Program.Original.imgL`): the rewritten header lies outside it.
-/
set_option maxRecDepth 100000

namespace Person.ConvHot
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Program.Original (origTree bytesL bytesL_size segs textSeg fo getL fetchL seg_text page_eq byteL
  imgL_size)
open Person.ConvGuard (codeI codeA)

noncomputable abbrev elfO : Elf := Person.Program.Original.elfL
noncomputable abbrev imgL : NoCompiler.ISA.RV64.Mixed.Image := Person.Program.Original.imgL

/-- The new segment's program header (`PT_LOAD`, `R E`, offset `0xf5000`, at `0x10e000`,
    `0x624` bytes, 4K-aligned). -/
def phdrBytes : List UInt8 := [0x01, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00, 0x50, 0x0f,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xe0, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xe0, 0x10,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x24, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x24, 0x06, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

theorem phdrBytes_length : phdrBytes.length = 56 := by decide

/-- `j 0x10e000` at `0x8d3e8`. -/
def jumpBytes : List UInt8 := [0x6f, 0x00, 0x98, 0x41]

theorem jumpBytes_length : jumpBytes.length = 4 := by decide

def rqBytes : List UInt8 := Person.L4Fast.candBytes

theorem rqBytes_length : rqBytes.length = 140 := Person.L4Fast.candBytes_length

/-- The new segment's bytes: `codeI`'s words, little-endian. -/
def segBytes : List UInt8 :=
  codeI.words.toList.flatMap fun w =>
    [UInt8.ofNat w.toNat, UInt8.ofNat (w.toNat / 256), UInt8.ofNat (w.toNat / 65536),
      UInt8.ofNat (w.toNat / 16777216)]

theorem segBytes_length : segBytes.length = 0x624 := by decide

def newSeg : Segment := ⟨0x10e000, 0xf5000, 0x624, 0x624, 5⟩

/-- The original with the rewritten program header. -/
noncomputable def elfP : Elf := patchElf elfO 0x238 phdrBytes
noncomputable def elf1 : Elf := patchElf elfP fo rqBytes
noncomputable def elf2 : Elf := patchElf elf1 0x7c3e8 jumpBytes
noncomputable def elfR : Elf := addSegment elf2 0xf5000 segBytes newSeg

noncomputable def imgR : NoCompiler.ISA.RV64.Mixed.Image :=
  joinImage elfR.bytes 0x8341c 0x7241c 0x5974c 0x10e000 0xf5000 0x624

theorem hs0 : 0x238 + phdrBytes.length ≤ elfO.bytes.size := by
  rw [phdrBytes_length]; show _ ≤ bytesL.size; rw [bytesL_size]; decide

theorem sizeP : elfP.bytes.size = 1000336 := (patch_size hs0).trans bytesL_size

theorem getP0 (i : Nat) : elfP.bytes.data[i]? =
    if 0x238 ≤ i ∧ i < 0x238 + 56 then phdrBytes[i - 0x238]? else elfO.bytes.data[i]? := by
  show (patchBytes elfO.bytes _ _).data[i]? = _
  rw [patch_get hs0, phdrBytes_length]

theorem hs1 : fo + rqBytes.length ≤ elfP.bytes.size := by
  rw [rqBytes_length, sizeP]; decide

theorem size1 : elf1.bytes.size = 1000336 := (patch_size hs1).trans sizeP

theorem get1 (i : Nat) : elf1.bytes.data[i]? =
    if fo ≤ i ∧ i < fo + 140 then rqBytes[i - fo]? else elfP.bytes.data[i]? := by
  show (patchBytes elfP.bytes _ _).data[i]? = _
  rw [patch_get hs1, rqBytes_length]

theorem hs2 : 0x7c3e8 + jumpBytes.length ≤ elf1.bytes.size := by
  rw [jumpBytes_length, size1]; decide

theorem size2 : elf2.bytes.size = 1000336 := (patch_size hs2).trans size1

theorem get2 (i : Nat) : elf2.bytes.data[i]? =
    if 0x7c3e8 ≤ i ∧ i < 0x7c3e8 + 4 then jumpBytes[i - 0x7c3e8]? else elf1.bytes.data[i]? := by
  show (patchBytes elf1.bytes _ _).data[i]? = _
  rw [patch_get hs2, jumpBytes_length]

theorem hsoff : elf2.bytes.size ≤ 0xf5000 := by rw [size2]; decide

theorem sizeR : elfR.bytes.size = 0xf5000 + 0x624 := by
  rw [elfR, addSegment_size _ _ _ _ hsoff, segBytes_length]

/-- Byte `j` of the patched image (`.text`, the gap, the new segment). -/
noncomputable def getR (j : Nat) : Option Byte :=
  if j < 0x5974c then
    (if 0x7c3e8 ≤ 0x7241c + j ∧ 0x7241c + j < 0x7c3e8 + 4 then jumpBytes[0x7241c + j - 0x7c3e8]?
     else if fo ≤ 0x7241c + j ∧ 0x7241c + j < fo + 140 then rqBytes[0x7241c + j - fo]?
     else if 0x238 ≤ 0x7241c + j ∧ 0x7241c + j < 0x238 + 56 then phdrBytes[0x7241c + j - 0x238]?
     else if 0x7241c + j < 1000336 then getP 17 origTree (0x7241c + j) else none).map toByte
  else if j < 0x8abe4 then some gapByte
  else if j < 0x8abe4 + 0x624 then (segBytes[j - 0x8abe4]?).map toByte
  else none

theorem voff_eq : (0x10e000 : Word).toNat - (0x8341c : Word).toNat = 0x8abe4 := by decide

theorem imgR_get : (fun j => imgR.bytes[j]?) = getR := by
  funext j
  show (joinImage elfR.bytes _ _ _ _ _ _).bytes[j]? = _
  rw [joinImage_get _ _ _ _ _ _ _ (by rw [sizeR]; decide) (by rw [sizeR]; omega) (by decide),
    voff_eq]
  unfold getR
  by_cases h1 : j < 0x5974c
  · simp only [h1, if_true, textImage_get, elfR, addSegment_get _ _ _ _ hsoff,
      show 0x7241c + j < elf2.bytes.size by rw [size2]; omega, get2, get1, getP0, elfO,
      Person.Program.Original.elfL, bytesL, treeBytes_get, Person.Program.Original.origSize_eq]
  · by_cases h2 : j < 0x8abe4
    · simp only [h1, h2, if_true, if_false]
    · simp only [h1, h2, if_false, textImage_get, elfR, addSegment_get _ _ _ _ hsoff,
        show ¬ 0xf5000 + (j - 0x8abe4) < elf2.bytes.size by rw [size2]; omega,
        show ¬ 0xf5000 + (j - 0x8abe4) < 0xf5000 by omega,
        show 0xf5000 + (j - 0x8abe4) - 0xf5000 = j - 0x8abe4 by omega,
        show (j - 0x8abe4 < 0x624) = (j < 0x8abe4 + 0x624) by apply propext; omega]

theorem fetchR : imgR.fetch = fetchG getR 0x8341c := by
  rw [fetch_eq_fetchG, imgR_get]; rfl

/-! ## The codes bound in the images -/

theorem bindA : bindB imgL codeA = true := by
  rw [bindB_eq, fetchL]; decide +kernel

/-- The new segment's bytes alone: what the image reads at its pcs, without the file tree. -/
def getS (j : Nat) : Option Byte :=
  if 0x8abe4 ≤ j ∧ j < 0x8abe4 + 0x624 then (segBytes[j - 0x8abe4]?).map toByte else none

theorem getR_getS {j : Nat} (h : 0x8abe4 ≤ j) : getR j = getS j := by
  unfold getR getS
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases h2 : j < 0x8abe4 + 0x624
  · rw [if_pos h2, if_pos ⟨h, h2⟩]
  · rw [if_neg h2, if_neg (by omega)]

theorem codeI_size : codeI.words.size = 393 := by decide

/-- The segment's words, read through `getS` (the kernel would rebuild the byte list at every
    read of the tree-backed reader). -/
theorem bindI : bindB imgR codeI = true := by
  rw [bindB_eq, fetchR, bindF_congr (g := fetchG getS 0x8341c) fun k hk => ?_]
  · native_decide
  · apply fetchG_congr
    intro i _
    apply getR_getS
    rw [codeI_size] at hk
    show 0x8abe4 ≤ ((0x10e000#64 + BitVec.ofNat 64 (4 * k)) - 0x8341c).toNat + i
    have : (0x10e000#64 + BitVec.ofNat 64 (4 * k) - 0x8341c).toNat = 0x8abe4 + 4 * k := by
      bv_omega
    omega

theorem bindJump : NoCompiler.Deployment.RV64.OutOfPlace.Zone.bindJumpB imgR ec
    Person.ConvGuard.eI = true := by
  rw [NoCompiler.Deployment.RV64.OutOfPlace.Zone.bindJumpB_eq, fetchR]; decide +kernel

theorem bindRqL : bindB imgL Person.RqFastL4.codeL = true := Person.L4Fast.bindL

theorem bindRqR : bindB imgR Person.RqFastL4.codeR = true := by
  rw [bindB_eq, fetchR]; decide +kernel

/-- A well-typed requant call in the final image reaches its return address
    while taking steps inside the conv and requant domain. -/
theorem rq_returns_final (E : SysEnv) (T : Typed.TokEnv) {s : NoCompiler.ISA.RV64.Mixed.State}
    (entry : Entry Person.RqContract.DL Person.RqContract.callR.e s.integer)
    (args : Person.RqContract.PreW (s.integer.reg 10) (s.integer.reg 11) (s.integer.reg 12)) :
    ∃ t, Core.Steps (stepM E imgR) (inP Drc) s t ∧
      t.integer.pc = s.integer.reg 1 ∧ t.integer.exit = none := by
  have included := domSubAll_sub (D' := Person.RqContract.DL) (D := Drc) (by native_decide)
  have lift {a b : State} (steps : Core.Steps (stepOf Person.RqFastL4.codeR)
      (inDom Person.RqContract.DL) a b) :
      Core.Steps (stepM E imgR) (inP Drc) { s with integer := a } { s with integer := b } := by
    induction steps with
    | refl => exact .refl _
    | step inside hw _ ih =>
      exact .step ⟨included _ inside.1, inside.2⟩ (stepM_of_step (step_lift bindRqR hw s)) ih
  obtain ⟨t, steps, pc, live⟩ := Person.RqContract.rqR_returns T entry args
  exact ⟨{ s with integer := t }, lift steps, pc, live⟩

/-! ## The two images fetch the same outside the patch and requant -/

/-- Below the text's end the two readers differ only at the jump and requant. -/
noncomputable def getT (j : Nat) : Option Byte := if j < 0x5974c then getR j else getL j

theorem getL_getT {j : Nat}
    (h1 : ¬ (0x7c3e8 ≤ 0x7241c + j ∧ 0x7241c + j < 0x7c3e8 + 4))
    (h2 : ¬ (fo ≤ 0x7241c + j ∧ 0x7241c + j < fo + 140)) : getL j = getT j := by
  unfold getT getL getR
  by_cases hj : j < 0x5974c
  · simp only [hj, h1, h2, if_true, if_false]
    simp only [show ¬ (0x238 ≤ 0x7241c + j ∧ 0x7241c + j < 0x238 + 56) by omega, if_false]
  · simp only [hj, if_false]

theorem hfetch (pc : Word) (hc : ¬ Dc.mem pc) (hq : ¬ Dq.mem pc) :
    imgL.fetch pc = imgR.fetch pc := by
  have hq' : ¬ Machine.Dom.mem ([(0x8dbf4, 140)] : Dom) pc := by
    rwa [show Dq = [(0x8dbf4, 140)] from Person.L4Fast.region_eq] at hq
  have h : ¬ Machine.Dom.mem ([(0x8d3e8, 4), (0x8dbf4, 140), (0x10e000, 0x624)] : Dom) pc := by
    simp only [Dc, Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      decide_eq_true_eq] at hc hq' ⊢
    omega
  have hT : fetchG getL 0x8341c pc = fetchG getT 0x8341c pc := by
    refine fetchG_eq_outside_list
      (ps := [0x8d3e6, 0x8dbf2, 0x10dffe]) (by decide) (by decide) (by decide)
      (win := [(0x9fcc, 4), (0xa7d8, 140), (0x8abe4, 0x624)]) (by decide) (fun j hj => ?_) ?_ pc h
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hj
      apply getL_getT <;> (try simp only [fo]) <;> omega
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide +kernel
  rw [fetchL, fetchR, hT]
  refine fetchG_join (TS := 0x5974c) (V := 0x8abe4) (SL := 0x624) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun j hj => ?_) (fun j h1 h2 => ?_) (fun j hj => ?_)
    (fun j hj => ?_) (fun p hp => ?_) pc ?_
  · unfold getT getL; rw [if_neg (by omega), if_neg (by omega)]
  · unfold getR; rw [if_neg (by omega), if_pos h2]
  · unfold getR; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · unfold getT; rw [if_pos hj]
  · rw [show p = 0x8341c + BitVec.ofNat 64 (0x5974c - 2) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, ← hp]
      bv_omega]
    decide +kernel
  · intro hc'; apply hc
    simp only [Dc, Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      decide_eq_true_eq]
    right; bv_omega

end Person.ConvHot
