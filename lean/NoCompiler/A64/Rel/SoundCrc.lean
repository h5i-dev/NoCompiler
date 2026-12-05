import NoCompiler.A64.Rel.SoundFp
import NoCompiler.Crc.Arm64
import NoCompiler.Crc.Table
import NoCompiler.Typed.Bytes

/-!
`crc32{c}` as byte steps (`crcRes`, Exec.lean): the terms' low word is upstream's `evalCrc32`.
The facts used are the instruction's, as a byte-wise CRC (`Crc.evalCrc32_fold`,
`Crc.evalCrc32_b8_zero`), and the table form of one byte step (`Crc.crcByteP_table`).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64 NoCompiler.Crc

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem crcTable_getD (c : Bool) {n : Nat} (hn : n < 256) :
    (crcTable c).getD n 0 = (step8P (polyOf c) (BitVec.ofNat 32 n)).setWidth 64 := by
  rw [table_eq, tableOf]
  simp [hn]

/-- The table entry term: `step8P` of the index, which is below 256. -/
theorem crcU_W (c : Bool) (x : Tm) (hx : (x.W ρ).toNat < 256) :
    (crcU c x).W ρ = (step8P (polyOf c) ((x.W ρ).setWidth 32)).setWidth 64 := by
  unfold crcU
  rw [nf_W]
  show (crcTable c).getD (x.W ρ).toNat 0 = _
  rw [crcTable_getD c hx]
  congr 2

/-- One byte step's low word is `crcByteP` of the accumulator's low word and the byte's low 8
    bits; the result is a zero-extended word. -/
theorem crcStep_W (c : Bool) (acc b : Tm) :
    (crcStep c acc b).W ρ =
      (crcByteP (polyOf c) ((acc.W ρ).setWidth 32) ((b.W ρ).setWidth 8)).setWidth 64 := by
  unfold crcStep
  have hx : ((nf (.rop .and (zx32T (nf (.rop .xor b acc))) (.lit 0xff))).W ρ).toNat < 256 := by
    rw [nf_W, Tm.W_rop, evalR, Tm.W_lit, BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [zx32T_W, nf_W, Tm.W_rop, evalR, W_nfSh, evalSh, Tm.W_lit] at hx ⊢
  rw [crcU_W c _ (by simpa only [nf_W, Tm.W_rop, evalR, zx32T_W, Tm.W_lit] using hx)]
  simp only [zx32T_W, nf_W, Tm.W_rop, evalR, Tm.W_lit]
  rw [crcByteP_table]
  have m32 : ∀ i, i < 32 → (0xFF#32).getLsbD i = decide (i < 8) := by decide
  have m64 : ∀ i, i < 64 → (0xff : Word).getLsbD i = decide (i < 8) := by decide
  have hi : (((((b.W ρ ^^^ acc.W ρ).setWidth 32).setWidth 64 &&& (0xff : Word))).setWidth 32) =
      ((acc.W ρ).setWidth 32 ^^^ ((b.W ρ).setWidth 8).setWidth 32) &&& 0xFF#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_xor, m32 i hi,
      m64 i (by omega), hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8, Bool.xor_comm, show i < 64 by omega]
    · simp [h8]
  rw [hi]
  generalize step8P (polyOf c) _ = z
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi']
  intro _; omega

/-- The low 8 bits of byte `i` of a word (a byte load of a 64-bit load's `i`-th byte). -/
theorem crcByteOf_W (C : Ctx ld ρ σ s p) (v : Tm) {i : Nat} (hi : i < 8) :
    ((crcByteOf ld v i).W ρ).setWidth 8 = ((v.W ρ) >>> (8 * i)).setWidth 8 := by
  unfold crcByteOf
  split
  · rename_i m a
    show ((ld .lbu m _).eval ρ).W.setWidth 8 = _
    rw [C.ld]
    simp only [Tm.eval_W]
    have h1 := Typed.Bytes.byte_ofNat_readLE (m.M ρ) (a.W ρ + BitVec.ofNat 64 i) (n := 1) (i := 0)
      (by decide) (by decide)
    have h8 := Typed.Bytes.byte_ofNat_readLE (m.M ρ) (a.W ρ) (n := 8) (i := i) (by decide) hi
    simp only [Typed.Bytes.byte, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero] at h1 h8
    simp only [Tm.W_ld, loadVal, read8, read64, nf_W, Tm.W_rop, evalR, Tm.W_lit]
    rw [h1, h8]
  · simp
  · simp only [nf_W, Tm.W_rop, evalR, W_nfSh, evalSh, Tm.W_lit]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have m64 : ∀ i, i < 64 → (0xff : Word).getLsbD i = decide (i < 8) := by decide
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      m64 j (by omega), hj, decide_true, Bool.true_and, Bool.and_true]

theorem crcRes_fold (C : Ctx ld ρ σ s p) (c : Bool) (v : Tm) :
    ∀ (l : List Nat), (∀ i ∈ l, i < 8) → ∀ acc : Tm,
      ((l.foldl (fun a i => crcStep c a (crcByteOf ld v i)) acc).W ρ).setWidth 32 =
        l.foldl (fun a i => crcByteP (polyOf c) a (((v.W ρ) >>> (8 * i)).setWidth 8))
          ((acc.W ρ).setWidth 32)
  | [], _, _ => rfl
  | i :: l, hl, acc => by
    simp only [List.foldl_cons]
    rw [crcRes_fold C c v l (fun j hj => hl j (List.mem_cons_of_mem _ hj)), crcStep_W c,
      crcByteOf_W C v (hl i List.mem_cons_self)]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_setWidth, hj]

theorem crcRes_W (C : Ctx ld ρ σ s p) (c : Bool) (sz : MemWidth) (acc v : Tm) :
    ((crcRes ld c sz acc v).W ρ).setWidth 32 =
      evalCrc32 c sz ((acc.W ρ).setWidth 32) (v.W ρ) := by
  rw [evalCrc32_fold]
  exact crcRes_fold C c v _ (fun i hi => by
    have := List.mem_range.1 hi
    have : sz.bytes ≤ 8 := by cases sz <;> decide
    omega) acc

theorem cov_crc32 (C : Ctx ld ρ σ s p) (c : Bool) (sz : MemWidth) (rd rn rm : Arm64.Reg) :
    Cov ρ (exec (.crc32 c sz rd rn rm) s) (step1 ld p (.crc32 c sz rd rn rm) σ) := by
  have e : exec (.crc32 c sz rd rn rm) s =
      (s.writeReg .W32 rd ((evalCrc32 c sz (s.readReg32 rn) (s.readReg64 rm)).zeroExtend 64)).advancePC := by
    simp only [A64.exec, execInstWithSvc, State.writeReg, State.writeReg32]
    congr 2
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth]
  rw [e]
  refine rep_wr1 C.rep C.pc .W32 rd ?_
  show (_ : Word).setWidth 32 = _
  rw [crcRes_W C, rd64_W C.rep, rd64_W C.rep]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_setWidth, hi, State.readReg32]

end

end NoCompiler.A64.Rel
