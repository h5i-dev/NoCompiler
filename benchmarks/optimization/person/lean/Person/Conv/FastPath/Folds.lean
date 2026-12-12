import Person.Conv.FastPath.Compare
import Person.Conv.Arithmetic.Sum
import Person.Conv.Guard.ImageCode
import NoCompiler.Rel.Summary.Sum
open NoCompiler.ISA.RV64

/-! The original and candidate machine folds as `accL` and `accR`. -/
namespace Person.Conv.FastPath.Folds
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.Conv.FastPath.Compare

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

/-- The value returned by `Person.Conv.FastPath.PairDot.pair_dot` is the packed accumulator used
    by `cmp_lanes`, given the contents of the packed weight buffer. -/
theorem pd_accR (m : Word → Byte) (input weights : Word) (n : Nat) (f0 f1 : Nat → Int)
    (hpack : ∀ i, i < 8 * n → loadVal .ld m (weights + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofInt 64 (f1 i * 2 ^ 24 + f0 i)) :
    Person.Conv.FastPath.PairDot.pd m input weights (8 * n) =
      accR n f0 f1 (fun i => (m (input + BitVec.ofNat 64 i)).toInt + 128) := by
  let term := fun i => loadVal .ld m (weights + BitVec.ofNat 64 (8 * i)) *
    (loadVal .lb m (input + BitVec.ofNat 64 i) + 128#64)
  have fold : ∀ k, Person.Conv.FastPath.PairDot.pd m input weights k = bsum k term := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Person.Conv.FastPath.PairDot.pd, bsum, ih]
  rw [fold, accR, ← bsum_group (fun i =>
    BitVec.ofInt 64 (f1 i * 2 ^ 24 + f0 i) *
      BitVec.ofInt 64 ((m (input + BitVec.ofNat 64 i)).toInt + 128))]
  apply bsum_congr
  intro i hi
  simp only [term, hpack i hi, Person.Conv.Arithmetic.Sum.lb_eq, BitVec.ofInt_add, sext_ofInt64]
  rfl

/-- The dot product depends only on bytes readable by the call's permission,
    which can be supplied by `Sig.spec` and `NoCompiler.ISA.RV64.Spec.perm`. -/
theorem pd_congr {P : Perm} {m m' : Word → Byte} {input weights : Word}
    (agree : ∀ a, P.readable a → m a = m' a) :
    ∀ n, (∀ i, i < n → P.canRead (input + BitVec.ofNat 64 i) 1) →
      (∀ i, i < n → P.canRead (weights + BitVec.ofNat 64 (8 * i)) 8) →
      Person.Conv.FastPath.PairDot.pd m input weights n = Person.Conv.FastPath.PairDot.pd m' input weights n
  | 0, _, _ => rfl
  | n + 1, xin, win => by
    have hx : m (input + BitVec.ofNat 64 n) = m' (input + BitVec.ofNat 64 n) :=
      agree _ (by simpa using xin n (by omega) 0 (by decide))
    have hw : loadVal .ld m (weights + BitVec.ofNat 64 (8 * n)) =
        loadVal .ld m' (weights + BitVec.ofNat 64 (8 * n)) := by
      have h := Machine.readLE_congr (n := 8) (a := weights + BitVec.ofNat 64 (8 * n))
        (fun i hi => agree _ (win n (by omega) i hi))
      exact congrArg (BitVec.ofNat 64) h
    rw [Person.Conv.FastPath.PairDot.pd, Person.Conv.FastPath.PairDot.pd,
      pd_congr agree n (fun i hi => xin i (by omega)) (fun i hi => win i (by omega)),
      hw, Person.Conv.Arithmetic.Sum.lb_eq, Person.Conv.Arithmetic.Sum.lb_eq, hx]

/-- Execute the pair-dot instructions. The result can be interpreted in any memory
    that agrees on the call's readable bytes and contains the packed weights there. -/
theorem pair_dot_accR {c : Code} {entry input weights : Word} {n : Nat}
    {P : Perm} {D : Dom} {s : State} {m : Word → Byte} {f0 f1 : Nat → Int}
    (hn0 : 0 < n) (hn : n < 2 ^ 32)
    (rdx : ∀ i, i < 8 * n → P.canRead (input + BitVec.ofNat 64 i) 1)
    (rdw : ∀ i, i < 64 * n → i % 8 = 0 → P.canRead (weights + BitVec.ofNat 64 i) 8)
    (al : ∀ i, i % 8 = 0 → aligned (weights + BitVec.ofNat 64 i) 8)
    (alEntry : aligned (entry + 4#64) 4)
    (code : Person.Conv.Run.HasI c entry Person.Conv.FastPath.PairDot.instrs)
    (dom : Machine.Dom.sub ([(entry, 4 * Person.Conv.FastPath.PairDot.instrs.length)] : Dom) D)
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
    Person.Conv.FastPath.PairDot.pair_dot hn0 hn rdx rdw al alEntry code dom pc live rfl a0 a1 a2 ra

/-- The pair-dot instruction sequence starts at its entry in the hot-patch code. -/
theorem pair_dot_codeI :
    Person.Conv.Run.HasI Person.ConvGuard.codeI 0x10e558#64 Person.Conv.FastPath.PairDot.instrs := by
  apply Person.Conv.Run.HasI.of _ Person.Conv.FastPath.PairDot.decodes
  have words : ∀ k : Fin Person.Conv.FastPath.PairDot.words.length,
      Person.ConvGuard.codeI.fetch (0x10e558#64 + BitVec.ofNat 64 (4 * k.val)) =
        some Person.Conv.FastPath.PairDot.words[k.val] := by decide +kernel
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

end Person.Conv.FastPath.Folds
