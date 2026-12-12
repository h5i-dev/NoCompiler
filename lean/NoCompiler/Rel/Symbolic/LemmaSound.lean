import NoCompiler.Rel.Symbolic.DecSound
import NoCompiler.Rel.Symbolic.Lemma
import NoCompiler.Rel.Symbolic.Arithmetic.Decide

/-
Soundness of the nonlinear lemmas (Rel/Symbolic/Lemma.lean): each lemma once, for all
instantiations; then the decision with hints (`decLem`) is sound when the decision it extends is.
-/
namespace NoCompiler.Rel
namespace NLemma

theorem leT_B (ρ : Env) (a b : Tm) : (leT a b).B ρ = decide ((a.W ρ).toNat ≤ (b.W ρ).toNat) := by
  show evalBr .bgeu (b.W ρ) (a.W ρ) = _
  simp only [evalBr, BitVec.ult]
  by_cases h : (a.W ρ).toNat ≤ (b.W ρ).toNat
  · simp [h, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

theorem ltT_B (ρ : Env) (a b : Tm) : (ltT a b).B ρ = decide ((a.W ρ).toNat < (b.W ρ).toNat) := by
  show evalBr .bltu (a.W ρ) (b.W ρ) = _
  simp only [evalBr, BitVec.ult]

theorem mulT_W (ρ : Env) (a b : Tm) :
    ((mulT a b).W ρ).toNat = (a.W ρ).toNat * (b.W ρ).toNat % 2 ^ 64 := by
  show (evalR .mul (a.W ρ) (b.W ρ)).toNat = _
  simp only [evalR, BitVec.toNat_mul]

theorem addT_W (ρ : Env) (a b : Tm) :
    ((addT a b).W ρ).toNat = ((a.W ρ).toNat + (b.W ρ).toNat) % 2 ^ 64 := by
  show (evalR .add (a.W ρ) (b.W ρ)).toNat = _
  simp only [evalR, BitVec.toNat_add]

theorem bounds_spec {B D : Tm} {x y : Word} (h : bounds B D = some (x, y)) :
    B = .lit x ∧ D = .lit y ∧ x.toNat * y.toNat < 2 ^ 64 := by
  unfold bounds at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl, by assumption⟩
    · cases h
  · cases h

theorem bounds31_spec {f : Nat → Nat → Nat} {B D : Tm} {x y : Word} (h : bounds31 f B D = some (x, y)) :
    B = .lit x ∧ D = .lit y ∧ f x.toNat y.toNat < 2 ^ 31 := by
  unfold bounds31 at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl, by assumption⟩
    · cases h
  · cases h

/-- A word below `2^31`: its low 32 bits, sign-extended, are itself. -/
theorem sext_low {v : Word} (h : v.toNat < 2 ^ 31) : (v.setWidth 32).signExtend 64 = v := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : (v.setWidth 32).msb = false := by
    simp only [BitVec.msb_eq_decide, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem addw_exact (x y : Word) (h : x.toNat + y.toNat < 2 ^ 31) : evalRW .addw x y = x + y := by
  have hs : (x + y).toNat < 2 ^ 31 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [evalRW, w32]
  rw [← BitVec.setWidth_add _ _ (by decide), sext_low hs]

theorem mulw_exact (x y : Word) (h : x.toNat * y.toNat < 2 ^ 31) : evalRW .mulw x y = x * y := by
  have hs : (x * y).toNat < 2 ^ 31 := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [evalRW, w32]
  rw [← BitVec.setWidth_mul _ _ (by decide), sext_low hs]

theorem eqT_B (ρ : Env) (a b : Tm) : (eqT a b).B ρ = (a.W ρ == b.W ρ) := rfl

private theorem sumFits {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : a ≤ (a + b) % 2 ^ 64) : a + b < 2 ^ 64 := by
  apply Classical.byContradiction
  intro outside
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem halfWordNat (n : Word) (small : n.toNat < 2 ^ 31) :
    (evalRW .srlw n 1#64).toNat = n.toNat / 2 := by
  have exactHalf : evalRW .srlw n 1#64 = BitVec.ofNat 64 (n.toNat / 2) := by
    apply BitVec.eq_of_toInt_eq
    change ((n.setWidth 32 >>> 1).signExtend 64).toInt = _
    rw [srliw_toInt _ _ (by decide), Nat.mod_eq_of_lt (by omega : n.toNat < 2 ^ 32)]
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp [Nat.mod_eq_of_lt (by omega : n.toNat / 2 < 2 ^ 64)]
  rw [exactHalf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 400000 in
/-- **Each lemma.** When the premises hold, so do the conclusions. -/
theorem inst_sound {l : NLemma} {args : List Tm} {ps cs : List Tm} (h : l.inst args = some (ps, cs))
    (ρ : Env) (hp : ∀ p ∈ ps, p.B ρ = true) : ∀ c ∈ cs, c.B ρ = true := by
  have lit : ∀ x : Word, ((Tm.lit x).W ρ) = x := fun _ => rfl
  match l, args, h with
  | .mulLe, [a, b, c, d, B, D], h =>
    simp only [inst, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, y⟩, hb, he⟩ := h
    cases he
    obtain ⟨rfl, rfl, hxy⟩ := bounds_spec hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      leT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨hab, hcd, hbx, hdy⟩ := hp
    have hbd : (b.W ρ).toNat * (d.W ρ).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul hbx hdy) hxy
    have hac : (a.W ρ).toNat * (c.W ρ).toNat ≤ (b.W ρ).toNat * (d.W ρ).toNat := Nat.mul_le_mul hab hcd
    rw [mulT_W, mulT_W, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hac hbd), Nat.mod_eq_of_lt hbd]
    exact hac
  | .rowMajor, [a, b, c, d, B, D], h =>
    simp only [inst, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, y⟩, hb, he⟩ := h
    cases he
    obtain ⟨rfl, rfl, hxy⟩ := bounds_spec hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      leT_B, ltT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨hab, hcd, hbx, hdy⟩ := hp
    have hbd : (b.W ρ).toNat * (d.W ρ).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul hbx hdy) hxy
    -- a·d + c < (a+1)·d ≤ b·d
    have hrow : (a.W ρ).toNat * (d.W ρ).toNat + (c.W ρ).toNat < (b.W ρ).toNat * (d.W ρ).toNat :=
      Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ hab)
    have had : (a.W ρ).toNat * (d.W ρ).toNat < 2 ^ 64 := by omega
    rw [addT_W, mulT_W, mulT_W, Nat.mod_eq_of_lt had, Nat.mod_eq_of_lt hbd,
      Nat.mod_eq_of_lt (by omega)]
    omega
  | .mulBound, [a, b, A, B], h =>
    simp only [inst, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, y⟩, hb, he⟩ := h
    cases he
    obtain ⟨rfl, rfl, hxy⟩ := bounds_spec hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      leT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨hax, hby⟩ := hp
    have hab := Nat.mul_le_mul hax hby
    rw [mulT_W, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hab hxy), BitVec.toNat_mul,
      Nat.mod_eq_of_lt hxy]
    exact hab
  | .prefixEnd, [addr, base, i, n, stride, limit, N, S], h =>
    simp only [inst, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, y⟩, hb, he⟩ := h
    cases he
    obtain ⟨rfl, rfl, hxy⟩ := bounds_spec hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      eqT_B, beq_iff_eq, leT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨addrEq, index, count, width, noWrap, before⟩ := hp
    have size := Nat.lt_of_le_of_lt (Nat.mul_le_mul count width) hxy
    have prefixLe := Nat.mul_le_mul_right (stride.W ρ).toNat index
    have prefixSize := Nat.lt_of_le_of_lt prefixLe size
    rw [addT_W, mulT_W, Nat.mod_eq_of_lt size] at noWrap before
    have baseLt := (base.W ρ).isLt
    have finishFits : (base.W ρ).toNat + (n.W ρ).toNat * (stride.W ρ).toNat < 2 ^ 64 := by
      apply Classical.byContradiction
      intro h
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at noWrap
      omega
    rw [Nat.mod_eq_of_lt finishFits] at before
    rw [addrEq, addT_W, mulT_W, Nat.mod_eq_of_lt prefixSize, Nat.mod_eq_of_lt (by omega)]
    omega
  | .prefixMono, [lo, hi, base, i, j, n, stride, N, S], h =>
    simp only [inst, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, y⟩, hb, he⟩ := h
    cases he
    obtain ⟨rfl, rfl, hxy⟩ := bounds_spec hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      eqT_B, beq_iff_eq, leT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨loEq, hiEq, indices, index, count, width, noWrap⟩ := hp
    have size := Nat.lt_of_le_of_lt (Nat.mul_le_mul count width) hxy
    have lowLe := Nat.mul_le_mul_right (stride.W ρ).toNat indices
    have highLe := Nat.mul_le_mul_right (stride.W ρ).toNat index
    rw [addT_W, mulT_W, Nat.mod_eq_of_lt size] at noWrap
    have finishFits := sumFits (base.W ρ).isLt size noWrap
    rw [loEq, hiEq, addT_W, addT_W, mulT_W, mulT_W,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt highLe size),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lowLe (Nat.lt_of_le_of_lt highLe size)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left highLe _) finishFits),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans lowLe highLe) _) finishFits)]
    exact Nat.add_le_add_left lowLe _
  | .pairEnd, [i, n, .lit I, .lit N], h =>
    simp only [inst, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i caps
      cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        leT_B, ltT_B, eqT_B, beq_iff_eq, lit, decide_eq_true_eq] at hp
      obtain ⟨index, count, even, branch⟩ := hp
      have parity := congrArg BitVec.toNat even
      change ((n.W ρ) &&& 1#64).toNat = 0 at parity
      rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at parity
      have fit : 2 * (i.W ρ).toNat + 4 < 2 ^ 63 := by omega
      change ((addT (mulT (.lit 2) i) (.lit 2)).W ρ).slt (n.W ρ) = true at branch
      have twice : ((mulT (.lit 2) i).W ρ).toNat = 2 * (i.W ρ).toNat := by
        rw [mulT_W]
        change (2 * (i.W ρ).toNat) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      have next : ((addT (mulT (.lit 2) i) (.lit 2)).W ρ).toNat = 2 * (i.W ρ).toNat + 2 := by
        rw [addT_W, twice]
        change (2 * (i.W ρ).toNat + 2) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        next, if_pos (by omega), if_pos (by omega)] at branch
      have offset (k : Nat) (small : k ≤ 4) :
          ((addT (mulT (.lit 2) i) (.lit (BitVec.ofNat 64 k))).W ρ).toNat =
            2 * (i.W ρ).toNat + k := by
        rw [addT_W, twice, lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by omega)
      intro claim member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · rw [leT_B, decide_eq_true_eq]
        change ((addT (mulT (.lit 2) i) (.lit 4#64)).W ρ).toNat ≤ _
        rw [offset 4 (by decide)]
        omega
      · rw [ltT_B, decide_eq_true_eq]
        change ((addT (mulT (.lit 2) i) (.lit 2#64)).W ρ).toNat < _
        rw [offset 2 (by decide)]
        omega
      · rw [ltT_B, decide_eq_true_eq]
        change ((addT (mulT (.lit 2) i) (.lit 3#64)).W ρ).toNat < _
        rw [offset 3 (by decide)]
        omega
    · cases h
  | .pairLast, [i, n, .lit I, .lit N], h =>
    simp only [inst, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i caps
      cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        leT_B, ltT_B, eqT_B, beq_iff_eq, lit, decide_eq_true_eq] at hp ⊢
      obtain ⟨index, count, even, inside, atEnd⟩ := hp
      have parity := congrArg BitVec.toNat even
      change ((n.W ρ) &&& 1#64).toNat = 0 at parity
      rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at parity
      have twice : ((mulT (.lit 2) i).W ρ).toNat = 2 * (i.W ρ).toNat := by
        rw [mulT_W]
        change (2 * (i.W ρ).toNat) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      have offset (k : Nat) (small : k ≤ 2) :
          ((addT (mulT (.lit 2) i) (.lit (BitVec.ofNat 64 k))).W ρ).toNat =
            2 * (i.W ρ).toNat + k := by
        rw [addT_W, twice, lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by omega)
      have inside' : 2 * (i.W ρ).toNat + 1 < (n.W ρ).toNat := by
        rw [← offset 1 (by decide)]
        exact inside
      let next := (addT (mulT (.lit 2) i) (.lit 2)).W ρ
      have nextNat : next.toNat = 2 * (i.W ρ).toNat + 2 := offset 2 (by decide)
      change (!next.slt (n.W ρ)) = true at atEnd
      have ended : (n.W ρ).toInt ≤ next.toInt := by
        apply Int.le_of_not_gt
        intro earlier
        rw [BitVec.slt_iff_toInt_lt.mpr earlier] at atEnd
        cases atEnd
      rw [BitVec.toInt_eq_toNat_of_lt (by omega : 2 * (n.W ρ).toNat < 2 ^ 64),
        BitVec.toInt_eq_toNat_of_lt (by rw [nextNat]; omega : 2 * next.toNat < 2 ^ 64),
        nextNat] at ended
      have half : evalRW .srlw (n.W ρ) 1#64 = i.W ρ + 1#64 := by
        apply BitVec.eq_of_toInt_eq
        change (((n.W ρ).setWidth 32 >>> 1).signExtend 64).toInt = _
        rw [srliw_toInt _ _ (by decide), Nat.mod_eq_of_lt (by omega)]
        have nextIndex : (i.W ρ + 1#64).toNat = (i.W ρ).toNat + 1 := by
          rw [BitVec.toNat_add]
          change ((i.W ρ).toNat + 1) % 2 ^ 64 = _
          exact Nat.mod_eq_of_lt (by omega)
        rw [BitVec.toInt_eq_toNat_of_lt (by rw [nextIndex]; omega), nextIndex]
        omega
      change i.W ρ = evalRW .srlw (n.W ρ) 1#64 - 1#64
      rw [half, BitVec.add_sub_cancel]
    · cases h
  | .halfUpper, [n, .lit N], h =>
    simp only [inst] at h
    split at h
    · rename_i cap
      cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, leT_B, lit,
        decide_eq_true_eq, Tm.W_rwop] at hp ⊢
      have fits : (n.W ρ).toNat < 2 ^ 31 := Nat.lt_of_le_of_lt hp cap
      change (evalRW .srlw (n.W ρ) 1#64).toNat ≤ _
      rw [halfWordNat _ fits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · cases h
  | .halfIndex, [i, n, .lit I, .lit N, .lit k], h =>
    simp only [inst, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i caps
      cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        leT_B, ltT_B, lit, decide_eq_true_eq, Tm.W_rwop] at hp ⊢
      obtain ⟨index, count, odd⟩ := hp
      rw [addT_W, mulT_W, lit, lit, BitVec.toNat_ofNat] at odd
      change ((2 * (i.W ρ).toNat) % 2 ^ 64 + (2 * k.toNat + 1) % 2 ^ 64) % 2 ^ 64
        < (n.W ρ).toNat at odd
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at odd
      have fits : (n.W ρ).toNat < 2 ^ 31 := Nat.lt_of_le_of_lt count caps.2
      change ((addT (.lit k) i).W ρ).toNat < (evalRW .srlw (n.W ρ) 1#64).toNat
      rw [addT_W, lit, Nat.mod_eq_of_lt (by omega), halfWordNat _ fits]
      omega
    · cases h
  | .leTrans, [a, b, c], h =>
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      leT_B, decide_eq_true_eq] at hp ⊢
    exact Nat.le_trans hp.1 hp.2
  | .offsetLt, [base, .lit a, .lit b, .lit cap], h =>
    simp only [inst, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        leT_B, ltT_B, lit, decide_eq_true_eq] at hp ⊢
      have lt : ((addT base (.lit a)).W ρ).toNat < ((addT base (.lit b)).W ρ).toNat := by
        rw [addT_W, addT_W, lit, lit, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      exact ⟨lt, Nat.le_of_lt lt⟩
    · cases h
  | .offsetLe, [base, .lit a, .lit b, .lit cap], h =>
    simp only [inst, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i bounds
      cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, leT_B, lit,
        decide_eq_true_eq] at hp ⊢
      rw [addT_W, addT_W, lit, lit, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact Nat.add_le_add_left bounds.1 _
    · cases h
  | .offsetLeSpan, [base, .lit a, .lit b, .lit c], h =>
    simp only [inst, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i bounds
      cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, leT_B, lit,
        decide_eq_true_eq] at hp ⊢
      have hb := (base.W ρ).isLt
      have hc := c.isLt
      rw [addT_W, lit] at hp
      have fits : (base.W ρ).toNat + c.toNat < 2 ^ 64 := by
        rcases Nat.lt_or_ge ((base.W ρ).toNat + c.toNat) (2 ^ 64) with h1 | h1
        · exact h1
        · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hp
          omega
      rw [addT_W, addT_W, lit, lit, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact Nat.add_le_add_left bounds.1 _
    · cases h
  | .cellBefore, [addr, base, offset, size, limit], h =>
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      eqT_B, beq_iff_eq, leT_B, ltT_B, decide_eq_true_eq] at hp ⊢
    obtain ⟨position, within, noWrap, before⟩ := hp
    have baseFits := (base.W ρ).isLt
    have sizeFits := (size.W ρ).isLt
    have limitFits := (limit.W ρ).isLt
    rw [addT_W] at noWrap before
    have finishFits := sumFits baseFits sizeFits noWrap
    rw [Nat.mod_eq_of_lt finishFits] at before
    have addressNat : (addr.W ρ).toNat = (base.W ρ).toNat + (offset.W ρ).toNat := by
      rw [position, addT_W, Nat.mod_eq_of_lt (by omega)]
    have nextNat : ((addT addr (.lit 1)).W ρ).toNat = (addr.W ρ).toNat + 1 := by
      rw [addT_W]
      change ((addr.W ρ).toNat + 1) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [nextNat]
    omega
  | .zeroLtUpper, [a, b], h =>
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      ltT_B, lit, decide_eq_true_eq] at hp ⊢
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  | .ltRightEq, [a, b, c], h =>
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      ltT_B, eqT_B, beq_iff_eq, decide_eq_true_eq] at hp ⊢
    rw [← hp.2]
    exact hp.1
  | .doubleLt, [i, n, .lit cap], h =>
    simp only [inst] at h
    split at h <;> try contradiction
    rename_i hc
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      ltT_B, lit, decide_eq_true_eq] at hp ⊢
    have hi : (i.W ρ).toNat < 2 ^ 63 := Nat.lt_of_lt_of_le hp.1 hc
    have twice : ((mulT (.lit 2) i).W ρ).toNat = 2 * (i.W ρ).toNat := by
      rw [mulT_W, lit]
      change (2 * (i.W ρ).toNat) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have hn := hp.2
    rw [addT_W, twice, lit] at hn
    change (2 * (i.W ρ).toNat + 1) % 2 ^ 64 < _ at hn
    rw [Nat.mod_eq_of_lt (by omega)] at hn
    rw [twice]
    omega
  | .diffEq, [a, b, c, d], h =>
    simp only [inst] at h
    split at h <;> try contradiction
    rename_i same
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      eqT_B, beq_iff_eq] at hp ⊢
    have eq := congrArg (·.W ρ) (beq_iff_eq.mp same)
    rw [norm_W, norm_W] at eq
    change a.W ρ - b.W ρ = c.W ρ - d.W ρ at eq
    have zero : c.W ρ - d.W ρ = 0#64 := by simpa only [hp, BitVec.sub_self] using eq.symm
    have result := congrArg (· + d.W ρ) zero
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using result
  | .ltLeBound, [a, b, c], h =>
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      ltT_B, leT_B, decide_eq_true_eq] at hp ⊢
    exact Nat.le_trans (Nat.le_of_lt hp.1) hp.2
  | .leLeftEq, [a, b, c], h =>
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      eqT_B, beq_iff_eq, leT_B, decide_eq_true_eq] at hp ⊢
    rw [hp.1]
    exact hp.2
  | .nonzeroUpper, [a, b], h =>
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, ltT_B, decide_eq_true_eq] at hp ⊢
    change (!(b.W ρ == 0#64)) = true
    have nonzero : b.W ρ ≠ 0#64 := by
      intro zero
      rw [zero, BitVec.toNat_zero] at hp
      exact Nat.not_lt_zero _ hp
    simp [nonzero]
  | .signedPositive, [a, .lit lo, .lit hi], h =>
    simp only [inst] at h
    split at h <;> try contradiction
    rename_i limits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at limits
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      leT_B, lit, decide_eq_true_eq] at hp ⊢
    have positive : 0 < (a.W ρ).toInt := by
      have small : 2 * (a.W ρ).toNat < 2 ^ 64 := by omega
      rw [BitVec.toInt_eq_toNat_of_lt small]
      omega
    change (!evalBr .bge 0#64 (a.W ρ)) = true
    simp [evalBr, BitVec.slt, BitVec.toInt_zero, positive]
  | .boundedSlt, [a, b, .lit A, .lit B, .blit less], h =>
    simp only [inst] at h
    split at h <;> try contradiction
    rename_i limits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at limits
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      leT_B, lit, eqT_B, beq_iff_eq, decide_eq_true_eq] at hp ⊢
    have ha : (a.W ρ).toInt = (a.W ρ).toNat :=
      BitVec.toInt_eq_toNat_of_lt (by have := limits.1; have := hp.1; omega)
    have hb : (b.W ρ).toInt = (b.W ρ).toNat :=
      BitVec.toInt_eq_toNat_of_lt (by have := limits.2; have := hp.2.1; omega)
    have cmp : (ltT a b).B ρ = less := by
      have hc := hp.2.2
      cases less
      · change (!(ltT a b).B ρ) = true at hc
        simpa using hc
      · exact hc
    rw [ltT_B] at cmp
    change evalR .slt (a.W ρ) (b.W ρ) = bool64 less
    simp [evalR, BitVec.slt, ha, hb, cmp]
  | .indexedSpan, [addr, base, index, count, .lit width, .lit stride, limit, .lit cap], h =>
    simp only [inst] at h
    split at h <;> try contradiction
    rename_i limits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at limits
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      eqT_B, beq_iff_eq, ltT_B, leT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨address, inside, capBound, noWrap, before⟩ := hp
    have sizeFits : (count.W ρ).toNat * stride.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ capBound) limits.2
    have offsetNext : (index.W ρ).toNat * stride.toNat + width.toNat ≤
        (count.W ρ).toNat * stride.toNat := by
      apply Nat.le_trans (Nat.add_le_add_left limits.1.2 _)
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ inside
    have offsetFits : (index.W ρ).toNat * stride.toNat < 2 ^ 64 := by omega
    rw [addT_W, mulT_W, lit, Nat.mod_eq_of_lt sizeFits] at noWrap before
    have finishFits := sumFits (base.W ρ).isLt sizeFits noWrap
    rw [Nat.mod_eq_of_lt finishFits] at before
    have addrNat : (addr.W ρ).toNat = (base.W ρ).toNat + (index.W ρ).toNat * stride.toNat := by
      rw [address, addT_W, mulT_W, lit, Nat.mod_eq_of_lt offsetFits,
        Nat.mod_eq_of_lt (by omega)]
    have nextNat : ((addT addr (.lit width)).W ρ).toNat = (addr.W ρ).toNat + width.toNat := by
      rw [addT_W, lit, Nat.mod_eq_of_lt (by omega)]
    have lastNat :
        ((addT addr (.lit (BitVec.ofNat 64 (width.toNat - 1)))).W ρ).toNat =
          (addr.W ρ).toNat + (width.toNat - 1) := by
      rw [addT_W, lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := width.isLt; omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [nextNat, lastNat, addrNat]
    omega
  | .ltOfConstLower, [.lit a, .lit b, c], h =>
    simp only [inst] at h
    split at h <;> try contradiction
    rename_i less
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, ltT_B, leT_B, lit,
      decide_eq_true_eq] at hp ⊢
    exact Nat.lt_of_lt_of_le less hp
  | .lastWordIndex, [index, count, .lit cap], h =>
    simp only [inst] at h
    split at h <;> try contradiction
    rename_i capFits
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      ltT_B, leT_B, lit, decide_eq_true_eq, eqT_B, beq_iff_eq] at hp ⊢
    obtain ⟨inside, extent, branch⟩ := hp
    have small : (index.W ρ).toNat + 1 < 2 ^ 31 := by omega
    have exactStep := addw_exact (index.W ρ) (1#64) (by simpa using small)
    have nextNat : (index.W ρ + 1#64).toNat = (index.W ρ).toNat + 1 := by
      rw [BitVec.toNat_add]
      change ((index.W ρ).toNat + 1) % 2 ^ 64 = (index.W ρ).toNat + 1
      exact Nat.mod_eq_of_lt (by omega)
    change (!((evalRW .addw (index.W ρ) 1#64).slt (count.W ρ))) = true at branch
    rw [exactStep] at branch
    have ended : (count.W ρ).toInt ≤ (index.W ρ + 1#64).toInt := by
      apply Int.le_of_not_gt
      intro earlier
      rw [BitVec.slt_iff_toInt_lt.mpr earlier] at branch
      cases branch
    rw [BitVec.toInt_eq_toNat_of_lt (by omega : 2 * (count.W ρ).toNat < 2 ^ 64),
      BitVec.toInt_eq_toNat_of_lt (by rw [nextNat]; omega :
        2 * (index.W ρ + 1#64).toNat < 2 ^ 64), nextNat] at ended
    have equal : index.W ρ + 1#64 = count.W ρ := BitVec.eq_of_toNat_eq (by rw [nextNat]; omega)
    change index.W ρ = count.W ρ - 1#64
    rw [← equal, BitVec.add_sub_cancel]
  | .signedLtToUnsigned, [a, b, .lit A, .lit B], h =>
    simp only [inst] at h
    split at h <;> try contradiction
    rename_i limits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at limits
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      leT_B, ltT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨ha, hb, hc⟩ := hp
    change (a.W ρ).slt (b.W ρ) = true at hc
    have lt := BitVec.slt_iff_toInt_lt.mp hc
    rw [BitVec.toInt_eq_toNat_of_lt (by omega : 2 * (a.W ρ).toNat < 2 ^ 64),
      BitVec.toInt_eq_toNat_of_lt (by omega : 2 * (b.W ρ).toNat < 2 ^ 64)] at lt
    exact Int.ofNat_lt.mp lt
  | .nextIndexLt, [index, count], h =>
    simp only [inst] at h
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Tm.B_bnot, ltT_B, eqT_B, Bool.not_eq_true', decide_eq_true_eq] at hp ⊢
    have below := hp.1
    have next : ((addT index (.lit 1)).W ρ).toNat = (index.W ρ).toNat + 1 := by
      rw [addT_W, lit]
      change ((index.W ρ).toNat + 1) % 2 ^ 64 = (index.W ρ).toNat + 1
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt below) (count.W ρ).isLt)
    rw [next]
    apply Nat.lt_of_le_of_ne (Nat.succ_le_of_lt below)
    intro equal
    have same := BitVec.eq_of_toNat_eq (next.trans equal)
    have ne := hp.2
    rw [same, beq_self_eq_true] at ne
    cases ne
  | .addwExact, [a, b, A, B], h =>
    simp only [inst, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, y⟩, hb, he⟩ := h
    cases he
    obtain ⟨rfl, rfl, hxy⟩ := bounds31_spec hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      eqT_B, beq_iff_eq, leT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨hax, hby⟩ := hp
    have exactWord := addw_exact (a.W ρ) (b.W ρ) (by omega)
    refine ⟨exactWord, ?_⟩
    change (evalRW .addw (a.W ρ) (b.W ρ)).toNat ≤ (x + y).toNat
    rw [exactWord, BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  | .mulwExact, [a, b, A, B], h =>
    simp only [inst, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, y⟩, hb, he⟩ := h
    cases he
    obtain ⟨rfl, rfl, hxy⟩ := bounds31_spec hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      eqT_B, beq_iff_eq, leT_B, lit, decide_eq_true_eq] at hp ⊢
    obtain ⟨hax, hby⟩ := hp
    have hab := Nat.mul_le_mul hax hby
    have exactWord := mulw_exact (a.W ρ) (b.W ρ) (Nat.lt_of_le_of_lt hab hxy)
    refine ⟨exactWord, ?_⟩
    change (evalRW .mulw (a.W ρ) (b.W ρ)).toNat ≤ (x * y).toNat
    rw [exactWord, BitVec.toNat_mul, BitVec.toNat_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hab hxy) (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hxy (by decide))]
    exact hab

end NLemma

theorem lemmaFacts_holds {ls : List Hint} {dec : Path → Tm → Option Bool} (hd : DecSound dec)
    {ρ : Env} {P : Path} (hP : P.Holds ρ) : (lemmaFacts ls dec P).Holds ρ := by
  intro q hq
  simp only [lemmaFacts, List.mem_flatMap] at hq
  obtain ⟨h, -, hq⟩ := hq
  split at hq
  · rename_i ps cs hi
    split at hq
    · rename_i hall
      obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 hq
      have hps : ∀ p ∈ ps, p.B ρ = true := fun p hp => by
        have := List.all_eq_true.1 hall p hp
        rw [← norm_B]; exact hd ρ P _ _ (by simpa using this) hP
      have hc := NLemma.inst_sound hi ρ hps c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [← norm_B, litOf_B] at hc
        simpa using hc
      · rw [litOf_B] at hc
        simpa using hc
    · cases hq
  · cases hq

/-- The decision with hints is sound. -/
theorem decLem_sound {ls : List Hint} {dec : Path → Tm → Option Bool} (hd : DecSound dec) :
    DecSound (decLem ls dec) := by
  intro ρ P c b h hP
  unfold decLem at h
  split at h
  · rename_i hb; cases h; exact hd ρ P c _ hb hP
  · split at h
    · cases h
    · split at h
      · cases h
      · refine hd ρ _ c b h ?_
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hP q hq
        · exact lemmaFacts_holds hd hP q hq

end NoCompiler.Rel
