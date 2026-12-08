import Person.ConvCmp
import NoCompiler.Rel.Reorder.Sum

/-! L's inner sum (the `ic` loop's fold) as `accL`: hvalL's arithmetic. -/
namespace Person.NestVal
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvCmp

theorem addw_lo (x y : Word) : (evalRW .addw x y).setWidth 32 = x.setWidth 32 + y.setWidth 32 := by
  simp only [evalRW, w32]; bv_decide

theorem wfold_addw : ∀ (n : Nat) (A : Word) (f : Nat → Word),
    (wfold (evalRW .addw) A f n).setWidth 32 = A.setWidth 32 + bsum n (fun i => (f i).setWidth 32)
  | 0, A, f => by simp [wfold, bsum]
  | n + 1, A, f => by
    rw [wfold, wfold_addw n, addw_lo, show n + 1 = 1 + n by omega, bsum_add]
    simp [bsum, BitVec.add_assoc, Nat.add_comm]

theorem sext_ofInt (a : BitVec 8) : BitVec.ofInt 32 a.toInt = a.signExtend 32 := by
  rw [← BitVec.toInt_signExtend_of_le (v := 32) (by omega), BitVec.ofInt_toInt]

theorem term_lo (a b : BitVec 8) :
    (evalRW .mulw (evalRW .addw 128#64 (a.signExtend 64)) (b.signExtend 64)).setWidth 32 =
      BitVec.ofInt 32 (a.toInt + 128) * BitVec.ofInt 32 b.toInt := by
  have ha : BitVec.ofInt 32 (a.toInt + 128) = a.signExtend 32 + 128#32 := by
    rw [BitVec.ofInt_add, sext_ofInt]; rfl
  have hb : BitVec.ofInt 32 b.toInt = b.signExtend 32 := sext_ofInt b
  rw [ha, hb]; simp only [evalRW, w32]; bv_decide

/-- **L's accumulator**: the fold of `mulw(addw(128, in), f)` over `D` steps from 0. -/
theorem accL_fold (m : Word → Byte) (IN FLb : Word) (D p oc : Nat) :
    (wfold (evalRW .addw) 0 (fun i =>
      evalRW .mulw (evalRW .addw 128#64 ((m (IN + BitVec.ofNat 64 (p * D) + BitVec.ofNat 64 i)).signExtend 64))
        ((m (FLb + BitVec.ofNat 64 (oc * D) + BitVec.ofNat 64 i)).signExtend 64)) D).setWidth 32 =
      accL D (fW m FLb D oc) (xIn m IN D p) := by
  rw [wfold_addw]
  simp only [term_lo, accL, xIn, fW, sb, BitVec.ofNat_add, BitVec.add_assoc]
  simp

theorem bsum_congr {w : Nat} {f g : Nat → BitVec w} : ∀ n, (∀ i, i < n → f i = g i) → bsum n f = bsum n g
  | 0, _ => rfl
  | n + 1, h => by rw [bsum, bsum, bsum_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem sext_ofInt64 (a : BitVec 8) : BitVec.ofInt 64 a.toInt = a.signExtend 64 := by
  rw [← BitVec.toInt_signExtend_of_le (v := 64) (by omega), BitVec.ofInt_toInt]

theorem BitVec.zero_add' (y : Word) : 0 + y = y := BitVec.zero_add y

theorem wsum_bsum : ∀ (n : Nat) (f : Nat → Word), wsum f n = bsum n f
  | 0, f => by simp [wsum, bsum]
  | n + 1, f => by
    rw [wsum, wsum_bsum n, show n + 1 = 1 + n by omega, bsum_add]
    simp [bsum, Nat.add_comm]

/-- **R's accumulator**: the 64-bit fold of eight packed words times eight offset inputs per step,
    given what the packed words and the input bytes are. -/
theorem accR_fold (W : Nat → Nat → Word) (b : Nat → Nat → BitVec 8) (D8 : Nat) (f0 f1 x : Nat → Int)
    (hW : ∀ t u, u < 8 → W t u = BitVec.ofInt 64 (f1 (8 * t + u) * 2 ^ 24 + f0 (8 * t + u)))
    (hx : ∀ t u, u < 8 → x (8 * t + u) = (b t u).toInt + 128) :
    wfold (· + ·) 0 (fun t => bsum 8 (fun u => W t u * ((b t u).signExtend 64 + 128#64))) D8 =
      accR D8 f0 f1 x := by
  rw [wfold_add, wsum_bsum, accR, BitVec.zero_add']
  apply bsum_congr; intro t _
  apply bsum_congr; intro u hu
  rw [hW t u hu, hx t u hu, BitVec.ofInt_add (n := 64) (b t u).toInt, sext_ofInt64]; rfl
