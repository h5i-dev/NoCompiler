import Person.ConvCmp
import Person.ConvSum
import Person.ConvGuardImgCode
import NoCompiler.Rel.Summary.Sum

/-! The original and candidate machine folds as `accL` and `accR`. -/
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

/-- A single checked dot-product term preserves the signed 32-bit partial sum. -/
theorem accL_step (f x : Nat → Int) (k : Nat) (g : Word)
    (term : g.setWidth 32 = BitVec.ofInt 32 (x k) * BitVec.ofInt 32 (f k)) :
    evalRW .addw ((accL k f x).signExtend 64) g =
      (accL (k + 1) f x).signExtend 64 := by
  simp only [evalRW, w32, setWidth_signExtend32, term, accL, bsum]

/-- A single checked packed term preserves the partial sum in groups of eight. -/
theorem accR_step (f0 f1 x : Nat → Int) (k : Nat) (g : Word)
    (term : g = bsum 8 (fun u =>
      BitVec.ofInt 64 (f1 (8 * k + u) * 2 ^ 24 + f0 (8 * k + u)) *
        BitVec.ofInt 64 (x (8 * k + u)))) :
    accR k f0 f1 x + g = accR (k + 1) f0 f1 x := by
  rw [term]
  rfl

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

/-- The value returned by `ConvPairDot.pair_dot` is the packed accumulator used
    by `cmp_lanes`, given the contents of the packed weight buffer. -/
theorem pd_accR (m : Word → Byte) (input weights : Word) (n : Nat) (f0 f1 : Nat → Int)
    (hpack : ∀ i, i < 8 * n → loadVal .ld m (weights + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofInt 64 (f1 i * 2 ^ 24 + f0 i)) :
    ConvPairDot.pd m input weights (8 * n) =
      accR n f0 f1 (fun i => (m (input + BitVec.ofNat 64 i)).toInt + 128) := by
  let term := fun i => loadVal .ld m (weights + BitVec.ofNat 64 (8 * i)) *
    (loadVal .lb m (input + BitVec.ofNat 64 i) + 128#64)
  have fold : ∀ k, ConvPairDot.pd m input weights k = bsum k term := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [ConvPairDot.pd, bsum, ih]
  rw [fold, accR, ← bsum_group (fun i =>
    BitVec.ofInt 64 (f1 i * 2 ^ 24 + f0 i) *
      BitVec.ofInt 64 ((m (input + BitVec.ofNat 64 i)).toInt + 128))]
  apply bsum_congr
  intro i hi
  simp only [term, hpack i hi, ConvSum.lb_eq, BitVec.ofInt_add, sext_ofInt64]
  rfl

/-- The dot product depends only on bytes readable by the call's permission,
    which can be supplied by `Sig.spec` and `Spec.perm`. -/
theorem pd_congr {P : Perm} {m m' : Word → Byte} {input weights : Word}
    (agree : ∀ a, P.readable a → m a = m' a) :
    ∀ n, (∀ i, i < n → P.canRead (input + BitVec.ofNat 64 i) 1) →
      (∀ i, i < n → P.canRead (weights + BitVec.ofNat 64 (8 * i)) 8) →
      ConvPairDot.pd m input weights n = ConvPairDot.pd m' input weights n
  | 0, _, _ => rfl
  | n + 1, xin, win => by
    have hx : m (input + BitVec.ofNat 64 n) = m' (input + BitVec.ofNat 64 n) :=
      agree _ (by simpa using xin n (by omega) 0 (by decide))
    have hw : loadVal .ld m (weights + BitVec.ofNat 64 (8 * n)) =
        loadVal .ld m' (weights + BitVec.ofNat 64 (8 * n)) := by
      have h := Shared.readLE_congr (n := 8) (a := weights + BitVec.ofNat 64 (8 * n))
        (fun i hi => agree _ (win n (by omega) i hi))
      exact congrArg (BitVec.ofNat 64) h
    rw [ConvPairDot.pd, ConvPairDot.pd,
      pd_congr agree n (fun i hi => xin i (by omega)) (fun i hi => win i (by omega)),
      hw, ConvSum.lb_eq, ConvSum.lb_eq, hx]

/-- Execute the pair-dot instructions. The result can be interpreted in any memory
    that agrees on the call's readable bytes and contains the packed weights there. -/
theorem pair_dot_accR {c : Code} {entry input weights : Word} {n : Nat}
    {P : Perm} {D : Dom} {s : State} {m : Word → Byte} {f0 f1 : Nat → Int}
    (hn0 : 0 < n) (hn : n < 2 ^ 32)
    (rdx : ∀ i, i < 8 * n → P.canRead (input + BitVec.ofNat 64 i) 1)
    (rdw : ∀ i, i < 64 * n → i % 8 = 0 → P.canRead (weights + BitVec.ofNat 64 i) 8)
    (al : ∀ i, i % 8 = 0 → aligned (weights + BitVec.ofNat 64 i) 8)
    (alEntry : aligned (entry + 4#64) 4)
    (code : Person.ConvRun.HasI c entry ConvPairDot.instrs)
    (dom : Shared.Dom.sub ([(entry, 4 * ConvPairDot.instrs.length)] : Dom) D)
    (pc : s.pc = entry) (live : s.exit = none) (a0 : s.reg 10 = input)
    (a1 : s.reg 11 = weights) (a2 : s.reg 12 = BitVec.ofNat 64 n) (ra : aligned (s.reg 1) 4)
    (agree : ∀ a, P.readable a → s.mem a = m a)
    (pack : ∀ i, i < 8 * n → loadVal .ld m (weights + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofInt 64 (f1 i * 2 ^ 24 + f0 i)) :
    Reach c P D (fun t =>
      t.pc = s.reg 1 ∧ t.exit = none ∧ t.mem = s.mem ∧
      t.reg 10 = accR n f0 f1 (fun i => (m (input + BitVec.ofNat 64 i)).toInt + 128) ∧
      ∀ r : Reg, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 →
        t.reg r = s.reg r) s := by
  have hpd := pd_congr agree (8 * n) rdx (fun i hi => rdw (8 * i) (by omega) (by omega))
  simpa only [hpd, pd_accR m input weights n f0 f1 pack] using
    ConvPairDot.pair_dot hn0 hn rdx rdw al alEntry code dom pc live rfl a0 a1 a2 ra

/-- The pair-dot instruction sequence starts at its entry in the hot-patch code. -/
theorem pair_dot_codeI :
    Person.ConvRun.HasI Person.ConvGuard.codeI 0x10e558#64 ConvPairDot.instrs := by
  apply Person.ConvRun.HasI.of _ ConvPairDot.decodes
  have words : ∀ k : Fin ConvPairDot.words.length,
      Person.ConvGuard.codeI.fetch (0x10e558#64 + BitVec.ofNat 64 (4 * k.val)) =
        some ConvPairDot.words[k.val] := by decide +kernel
  intro k hk
  exact words ⟨k, hk⟩

theorem BitVec.zero_add' (y : Word) : 0 + y = y := BitVec.zero_add y

theorem wsum_bsum : ∀ (n : Nat) (f : Nat → Word), wsum f n = bsum n f
  | 0, f => by simp [wsum, bsum]
  | n + 1, f => by
    rw [wsum, wsum_bsum n, show n + 1 = 1 + n by omega, bsum_add]
    simp [bsum, Nat.add_comm]

/-- **R's accumulator**: the 64-bit fold of eight packed words times eight offset inputs per step,
    given what the packed words and the input bytes are. -/
theorem accR_fold (W : Nat → Nat → Word) (b : Nat → Nat → BitVec 8) (D8 : Nat) (f0 f1 x : Nat → Int)
    (hW : ∀ t < D8, ∀ u < 8, W t u = BitVec.ofInt 64 (f1 (8 * t + u) * 2 ^ 24 + f0 (8 * t + u)))
    (hx : ∀ t < D8, ∀ u < 8, x (8 * t + u) = (b t u).toInt + 128) :
    wfold (· + ·) 0 (fun t => bsum 8 (fun u => W t u * ((b t u).signExtend 64 + 128#64))) D8 =
      accR D8 f0 f1 x := by
  rw [wfold_add, wsum_bsum, accR, BitVec.zero_add']
  apply bsum_congr; intro t ht
  apply bsum_congr; intro u hu
  rw [hW t ht u hu, hx t ht u hu, BitVec.ofInt_add (n := 64) (b t u).toInt, sext_ofInt64]; rfl

namespace Person.NestVal

/-- L's cell index: `p·OD + oc` with `oc < OD`. -/
theorem idxL {p oc OD : Nat} (h : oc < OD) : (p * OD + oc) % OD = oc ∧ (p * OD + oc) / OD = p := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

/-- R's two cells: `p·OD + 2j + e` (`e ≤ 1`, `2j + 1 < OD`): channel `2j + e`, pair `2j`, lane `e`. -/
theorem idxR {p j e OD : Nat} (he : e ≤ 1) (h : 2 * j + 1 < OD) :
    (p * OD + (2 * j + e)) % OD = 2 * j + e ∧ (p * OD + (2 * j + e)) / OD = p ∧
      2 * ((2 * j + e) / 2) = 2 * j ∧ (2 * j + e) % 2 = e := by
  obtain ⟨a, b⟩ := idxL (p := p) (by omega : 2 * j + e < OD)
  refine ⟨a, b, by omega, by omega⟩

/-- An address below the output (which lies below the zone) is outside both. -/
theorem outside (y O b : Word) (len zh : Nat) (hy : y.toNat < O.toNat) (hO : O.toNat + len ≤ b.toNat)
    (hb : b.toNat + zh < 2 ^ 64) : ¬ (y - O).toNat < len ∧ ¬ (y - b).toNat < zh := by
  have h1 := BitVec.toNat_sub y O
  have h2 := BitVec.toNat_sub y b
  have hl := y.isLt
  rw [Nat.mod_eq_of_lt (by omega)] at h1 h2
  omega

end Person.NestVal
