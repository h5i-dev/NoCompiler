import Person.ConvE2E
import Person.Conv.FastPath.CandidatePre
import Person.Conv.Guard.Spec
open NoCompiler.ISA.RV64

/-! Shared block words of the real convolution entry. Only the argument
spans read by the preludes are used to transport this valuation. -/
namespace Person.Fast.FirstCellInputs
open NoCompiler NoCompiler.Rel NoCompiler.Machine NoCompiler.Typed
open Person.ConvGuard (H W D OD outP biasP r32)
open Person.Conv.FastPath.CandidatePre (σL)
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ)

def blockWordsOf (reg : Nat → Word) (height width depth channels : Nat)
    (p44 p28 p40 bias output : Word) : Nat → Word
  | 2 => reg 2 - 2384#64
  | 3 => BitVec.ofNat 64 height
  | 4 => BitVec.ofNat 64 width
  | 10 => p44
  | 13 => p28
  | 15 => p40
  | 17 => bias
  | 29 => output
  | 30 => BitVec.ofNat 64 channels
  | 31 => BitVec.ofNat 64 depth
  | i => reg i

def blockWords (s : State) : Nat → Word :=
  blockWordsOf (regN s) (H s) (W s) (D s) (OD s)
    (loadVal .lw s.mem (regN s 10 + 44#64))
    (loadVal .lw s.mem (regN s 10 + 28#64))
    (loadVal .lw s.mem (regN s 10 + 40#64)) (biasP s) (outP s)

theorem bound (s : State) : Person.ConvReorder.WB s (blockWords s) := by
  exact ⟨rfl, rfl⟩

theorem output (s : State) : blockWords s 29 = outP s := rfl

theorem count {s : State} (guard : Person.ConvGuard.Guard s) :
    (blockWords s 3 * blockWords s 4 * blockWords s 30).toNat = H s * W s * OD s := by
  obtain ⟨_, h, _, w, _, _, _, _, d, _⟩ := (Person.ConvGuard.spec_of_guard s guard).bounds
  have area := Nat.mul_le_mul h w
  have volume := Nat.mul_le_mul area d
  change (BitVec.ofNat 64 (H s) * BitVec.ofNat 64 (W s) *
    BitVec.ofNat 64 (OD s)).toNat = _
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : H s < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : W s < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : H s * W s < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : OD s < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : H s * W s * OD s < 2 ^ 64)]

private theorem reg_word {ι : Val} {x : Word} {i : Nat} (h : HasInt ι x ⟨0, [(1, i)]⟩) :
    x = BitVec.ofInt 64 (ι i) := by
  have eq := h
  simp [HasInt, IExpr.eval] at eq
  have lt := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  omega

private theorem cap_byte {ι : Val} {F : TokFp} {c : Cap} {j size : Nat} {mode : Mode}
    {heap : Bool} {fields : List Field} {off i : Nat}
    (cap : c = ⟨.tt, .bytes ⟨⟨0, [(1, j)]⟩, ⟨(size : Int), []⟩, mode, heap, fields⟩⟩)
    (hits : off + i < size) :
    c.fp ι F (BitVec.ofInt 64 (ι j) + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [cap]
  simp only [Cap.fp, Cap.regions, BytesCap.region, Constr.eval, ite_true,
    List.mem_singleton, exists_eq_left, IExpr.eval, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Int.one_mul, Int.add_zero, Int.zero_add]
  change (BitVec.ofInt 64 (ι j) + BitVec.ofNat 64 off + BitVec.ofNat 64 i -
    BitVec.ofInt 64 (ι j)).toNat < size
  rw [show BitVec.ofInt 64 (ι j) + BitVec.ofNat 64 off + BitVec.ofNat 64 i -
    BitVec.ofInt 64 (ι j) = BitVec.ofNat 64 (off + i) by rw [BitVec.ofNat_add]; bv_omega]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hits

private theorem params_cap : σL.entryCaps[0]'(by decide) =
    ⟨.tt, .bytes ⟨⟨0, [(1, 0)]⟩, ⟨48, []⟩, .ro, false, []⟩⟩ := rfl

/-- Bytes of the three typed argument structures are outside the
candidate frame, independently of the ordering of their addresses. -/
theorem argument_bytes_outside {s : State} {frameSize : Nat} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s)
    (layout : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s frameSize).mem x)
    (off i : Nat) :
    (off + i < 48 → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s frameSize).mem
      (s.reg 10 + BitVec.ofNat 64 off + BitVec.ofNat 64 i)) ∧
    (off + i < 24 → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s frameSize).mem
      (s.reg 13 + BitVec.ofNat 64 off + BitVec.ofNat 64 i)) ∧
    (off + i < 24 → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s frameSize).mem
      (s.reg 15 + BitVec.ofNat 64 off + BitVec.ofNat 64 i)) := by
  have r10 : s.reg 10 = BitVec.ofInt 64 (ι 0) :=
    reg_word (pre.1 (10, ⟨0, [(1, 0)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have r13 : s.reg 13 = BitVec.ofInt 64 (ι 3) :=
    reg_word (pre.1 (13, ⟨0, [(1, 3)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have r15 : s.reg 15 = BitVec.ofInt 64 (ι 5) :=
    reg_word (pre.1 (15, ⟨0, [(1, 5)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  rw [r10, r13, r15]
  exact ⟨fun h => layout _ (List.getElem_mem _) _ (cap_byte params_cap h),
    fun h => layout _ (List.getElem_mem _) _ (cap_byte Person.Conv.FastPath.CandidatePre.c3_eq h),
    fun h => layout _ (List.getElem_mem _) _ (cap_byte Person.Conv.FastPath.CandidatePre.c5_eq h)⟩

set_option maxHeartbeats 750000 in
/-- Both ELF data views supply identical scalar words to the block
certificate under the existing typed readable footprint. -/
theorem agree {l r : State} {Z : Word → Prop} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F l) (data : AgZ Z l r)
    (reads : ∀ x, ((σL.spec T).perm (ι, F) l).readable x → ¬ Z x) :
    blockWords l = blockWords r := by
  have regs (i : Nat) : regN l i = regN r i := by
    by_cases lt : i < 32
    · simpa only [regN, dite_eq_left lt, NoCompiler.ISA.RV64.Lowering.view, Option.elim] using data.reg (some ⟨i, lt⟩) rfl
    · simp only [regN, dite_eq_right lt]
  have reg10 : regN l 10 = BitVec.ofInt 64 (ι 0) :=
    reg_word (pre.1 (10, ⟨0, [(1, 0)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have reg13 : regN l 13 = BitVec.ofInt 64 (ι 3) :=
    reg_word (pre.1 (13, ⟨0, [(1, 3)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have reg15 : regN l 15 = BitVec.ofInt 64 (ι 5) :=
    reg_word (pre.1 (15, ⟨0, [(1, 5)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have reg2 : regN l 2 = BitVec.ofInt 64 (ι 7) :=
    reg_word (pre.1 (2, ⟨0, [(1, 7)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have read {c : Cap} (member : c ∈ σL.entryCaps) {base : Word} {off width : Nat}
      (bytes : ∀ i < width, c.fp ι F (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i)) :
      readLE l.mem (base + BitVec.ofNat 64 off) width =
        readLE r.mem (base + BitVec.ofNat 64 off) width := by
    apply Machine.readLE_congr
    intro i hi
    exact data.mem _ (reads _ (Person.Conv.FastPath.CandidatePre.fp_readable σL T member (bytes i hi)))
  have params (off : Nat) (bound : off + 4 ≤ 48) :
      readLE l.mem (regN l 10 + BitVec.ofNat 64 off) 4 =
        readLE r.mem (regN r 10 + BitVec.ofNat 64 off) 4 := by
    rw [← regs 10, reg10]
    exact read (List.getElem_mem _) (fun i hi => cap_byte (size := 48) params_cap (by omega))
  have shape (off : Nat) (bound : off + 4 ≤ 24) :
      readLE l.mem (regN l 13 + BitVec.ofNat 64 off) 4 =
        readLE r.mem (regN r 13 + BitVec.ofNat 64 off) 4 := by
    rw [← regs 13, reg13]
    exact read (List.getElem_mem _) (fun i hi => cap_byte (size := 24) Person.Conv.FastPath.CandidatePre.c3_eq (by omega))
  have filter :
      readLE l.mem (regN l 15 + 4#64) 4 = readLE r.mem (regN r 15 + 4#64) 4 := by
    rw [← regs 15, reg15]
    exact read (List.getElem_mem _) (fun i hi => cap_byte (size := 24) (off := 4) Person.Conv.FastPath.CandidatePre.c5_eq (by omega))
  have arg (off : Nat) (bound : off + 8 ≤ 24) :
      readLE l.mem (regN l 2 + BitVec.ofNat 64 off) 8 =
        readLE r.mem (regN r 2 + BitVec.ofNat 64 off) 8 := by
    rw [← regs 2, reg2]
    exact read Person.Conv.FastPath.CandidatePre.cSA_mem (fun i hi => cap_byte (size := 24) Person.Conv.FastPath.CandidatePre.cSA_eq (by omega))
  have h : H l = H r := by
    have field := shape 8 (by decide)
    change readLE l.mem (regN l 13 + 8#64) 4 = readLE r.mem (regN r 13 + 8#64) 4 at field
    unfold H r32
    rw [field]
  have w : W l = W r := by
    have field := shape 12 (by decide)
    change readLE l.mem (regN l 13 + 12#64) 4 = readLE r.mem (regN r 13 + 12#64) 4 at field
    unfold W r32
    rw [field]
  have d : D l = D r := by
    have field := shape 16 (by decide)
    change readLE l.mem (regN l 13 + 16#64) 4 = readLE r.mem (regN r 13 + 16#64) 4 at field
    unfold D r32
    rw [field]
  have od : OD l = OD r := by
    unfold OD r32
    rw [filter]
  have readParam (off : Nat) (bound : off + 4 ≤ 48) :
      loadVal .lw l.mem (regN l 10 + BitVec.ofNat 64 off) =
        loadVal .lw r.mem (regN r 10 + BitVec.ofNat 64 off) := by
    have read := params off bound
    rw [← regs 10] at read ⊢
    exact NoCompiler.Rel.loadVal_congr .lw read
  have out : outP l = outP r := by
    unfold outP Person.ConvGuard.stk
    have read := arg 16 (by decide)
    rw [← regs 2] at read ⊢
    exact NoCompiler.Rel.loadVal_congr .ld read
  have biasRead := arg 0 (by decide)
  change readLE l.mem (regN l 2 + 0#64) 8 = readLE r.mem (regN r 2 + 0#64) 8 at biasRead
  simp only [BitVec.add_zero] at biasRead
  have bias : biasP l = biasP r := by
    unfold biasP
    rw [← regs 2] at biasRead ⊢
    exact NoCompiler.Rel.loadVal_congr .ld biasRead
  unfold blockWords
  rw [readParam 44 (by decide), readParam 28 (by decide), readParam 40 (by decide),
    bias, out, h, w, d, od, show regN l = regN r from funext regs]

#print axioms agree
end Person.Fast.FirstCellInputs
