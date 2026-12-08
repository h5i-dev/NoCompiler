import NoCompiler.Typed.Checker.Soundness.ArithFacts

/-
Soundness of `Fn.arith2Mul` (NoCompiler/Typed/ArithExt.lean): products of operands with
entailed ranges (between the corner products), and `or`/`ori` with a constant whose bits are
all set from some `k` up.
-/
namespace NoCompiler.Typed

variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val}

theorem mul_between {t l u c : Int} (h1 : l ≤ t) (h2 : t ≤ u) :
    min (l * c) (u * c) ≤ t * c ∧ t * c ≤ max (l * c) (u * c) := by
  rcases Int.le_total 0 c with hc | hc
  · have := Int.mul_le_mul_of_nonneg_right h1 hc
    have := Int.mul_le_mul_of_nonneg_right h2 hc
    omega
  · have := Int.mul_le_mul_of_nonpos_right h1 hc
    have := Int.mul_le_mul_of_nonpos_right h2 hc
    omega

/-- A product lies between the corner products of its factors' ranges. -/
theorem corners {a b l1 u1 l2 u2 : Int} (ha : l1 ≤ a ∧ a ≤ u1) (hb : l2 ≤ b ∧ b ≤ u2) :
    min (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2)) ≤ a * b ∧
    a * b ≤ max (max (l1 * l2) (l1 * u2)) (max (u1 * l2) (u1 * u2)) := by
  have h1 := mul_between (c := b) ha.1 ha.2
  have h2 := mul_between (c := l1) hb.1 hb.2
  have h3 := mul_between (c := u1) hb.1 hb.2
  rw [Int.mul_comm l2 l1, Int.mul_comm u2 l1, Int.mul_comm b l1] at h2
  rw [Int.mul_comm l2 u1, Int.mul_comm u2 u1, Int.mul_comm b u1] at h3
  omega

theorem mul_self_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem hasInt_mulVal {ι ι' : Val} {a b : Word} {e1 e2 : IExpr} {x : Var} (h1 : HasInt ι a e1)
    (h2 : HasInt ι b e2) (hx : ι' x = e1.eval ι * e2.eval ι) : HasInt ι' (a * b) (.var x) := by
  unfold HasInt at *
  rw [BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul, c64,
    Int.emod_emod_of_dvd _ (Int.dvd_refl _), IExpr.eval_var, hx, Int.mul_emod, h1, h2,
    ← Int.mul_emod]

/-- `w ||| c` with `c = 2^64 − 2^k`: the low `k` bits of `w`, plus `c`. -/
theorem or_high (w c : Word) (k : Nat) (hc : c.toNat + 2 ^ k = 2 ^ 64) :
    (w ||| c).toNat = w.toNat % 2 ^ k + c.toNat := by
  have h1 : w ||| c = (w &&& ~~~c) ||| c := by
    ext i; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
    cases w[i] <;> cases c[i] <;> rfl
  have h2 : (w &&& ~~~c) &&& c = 0#64 := by
    ext i; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases w[i] <;> cases c[i] <;> rfl
  rw [h1, ← BitVec.add_eq_or_of_and_eq_zero _ _ h2, BitVec.toNat_add, BitVec.toNat_and,
    BitVec.toNat_not]
  have hk : 2 ^ 64 - 1 - c.toNat = 2 ^ k - 1 := by omega
  rw [hk, Nat.and_two_pow_sub_one_eq_mod]
  have := Nat.mod_lt w.toNat (Nat.two_pow_pos k)
  rw [Nat.mod_eq_of_lt (by omega)]

theorem Fn.orHigh_sound (hprot : ∀ x ∈ f.protectedVars, x < f.fresh) {S S' : STy} {s : State}
    {ι : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F) {rd : Reg} (hrd : rd ≠ 2) {e : IExpr}
    {w wc : Word} (hre : HasInt ι w e) (hem : e.maxVar ≤ S.maxVar) {cu : Nat}
    (hc : wc.toNat = cu) (ha : Fn.orHigh S rd (f.freshAt S) e cu = some S') :
    ∃ ι', (∀ y : Nat, y < f.fresh → ι' y = ι y) ∧
      Inv f T P s0 ι0 S' ((s.setReg rd (w ||| wc)).setPc (s.pc + 4)) ι' F ∧
      ((s.setReg rd (w ||| wc)).setPc (s.pc + 4)).pc = s.pc + 4 := by
  unfold Fn.orHigh at ha
  split at ha
  · rename_i k hk
    simp only [Option.some.injEq] at ha; subst ha
    have hk' := List.find?_some hk
    have hmem := List.mem_of_find?_eq_some hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk'
    simp only [List.mem_range] at hmem
    obtain ⟨-, hk2⟩ := hk'
    let vs : List Int := [((w.toNat % 2 ^ k : Nat) : Int)]
    refine hI.fresh4 hprot hrd vs _ _ _ ?_
      (lowFacts_holds (by omega) (hre.of_eq (Fn.eval_setFrom_old hem ι vs).symm)
        (by simp [vs, setFrom_x]))
    unfold HasInt
    have ho := or_high w wc k (by omega)
    have hwl := Nat.mod_lt w.toNat (Nat.two_pow_pos k)
    have hp : ((2 ^ k : Nat) : Int) = 2 ^ k := by norm_cast
    simp only [IExpr.eval_add, IExpr.eval_var, IExpr.eval_lit, vs, setFrom_x, ho]
    push_cast
    omega
  · cases ha

theorem Fn.prodFor_sound {S : STy} {ι : Val} (hh : ∀ p ∈ S.hyps, p.holds ι) {e1 e2 z : IExpr}
    (h : Fn.prodFor S e1 e2 = some z) : z.eval ι = e1.eval ι * e2.eval ι := by
  unfold Fn.prodFor at h
  obtain ⟨p, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  have hz := STy.prodHyps_holds hh hm
  have eqv : ∀ a b : IExpr, a.same b = true ∨ S.entC (.eq a b) = true → a.eval ι = b.eval ι := by
    intro a b hab
    rcases hab with hab | hab
    · exact IExpr.eval_of_same hab ι
    · simpa [Constr.holds, Constr.eval] using STy.entC_sound hab hh
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hp
  rw [hz]
  rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [eqv _ _ ha, eqv _ _ hb]
  · rw [eqv _ _ ha, eqv _ _ hb, Int.mul_comm]

theorem Fn.prodFor_maxVar {S : STy} {e1 e2 z : IExpr} (h : Fn.prodFor S e1 e2 = some z) :
    z.maxVar ≤ S.maxVar := by
  unfold Fn.prodFor at h
  obtain ⟨p, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hf
  unfold STy.prodHyps at hm
  obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.1 hm
  cases q <;> simp only [reduceCtorEq, Option.some.injEq] at hqe
  subst hqe
  unfold STy.hyps at hq
  rcases List.mem_append.1 hq with hq | hq
  · have := STy.le_maxVar_fact hq
    dsimp only
    simp only [Constr.maxVar] at this; omega
  · obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hq
    split at hc <;> simp [Constr.imp] at hc

/-- The corner facts of a product hold for the fresh valuation with `x` the product. -/
theorem Fn.mulCorners_holds {S : STy} {ι : Val} (hh : ∀ p ∈ S.hyps, p.holds ι) {e1 e2 : IExpr}
    (hm1 : e1.maxVar ≤ S.maxVar) (hm2 : e2.maxVar ≤ S.maxVar) {vs : List Int}
    (hx : setFrom ι (f.freshAt S) vs (f.freshAt S) = e1.eval ι * e2.eval ι) :
    ∀ p ∈ Fn.mulCorners S (f.freshAt S) e1 e2, p.holds (setFrom ι (f.freshAt S) vs) := by
  intro p hp
  unfold Fn.mulCorners at hp
  split at hp
  · rename_i l1 u1 l2 u2 _ _ _ _
    split at hp
    · rename_i hent
      simp only [Bool.and_eq_true] at hent
      obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hent
      have c1 := STy.ent_sound g1 hh
      have c2 := STy.ent_sound g2 hh
      have c3 := STy.ent_sound g3 hh
      have c4 := STy.ent_sound g4 hh
      simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit] at c1 c2 c3 c4
      have hb := corners ⟨c1, c2⟩ ⟨c3, c4⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl) | hp
      · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
          IExpr.eval_lit, hx]; omega
      · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
          IExpr.eval_lit, hx]; omega
      · split at hp
        · rename_i heq; subst heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
            IExpr.eval_lit, hx]
          exact mul_self_nonneg' _
        · simp at hp
    · simp at hp
  · simp at hp

/-- `divw` of a nonnegative `i32` by a positive one: the integer quotient. -/
theorem divw_small {x y : Word} {a b : Int} (hx : (x.toNat : Int) % 2 ^ 64 = a % 2 ^ 64)
    (hy : (y.toNat : Int) % 2 ^ 64 = b % 2 ^ 64) (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 31)
    (hb0 : 1 ≤ b) (hb1 : b < 2 ^ 31) :
    ((evalRW .divw x y).toNat : Int) = a / b := by
  have hxl := x.isLt; have hyl := y.isLt
  have hxa : (x.toNat : Int) = a := by omega
  have hyb : (y.toNat : Int) = b := by omega
  have hX : (x.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hY : (y.setWidth 32).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have mx : (x.setWidth 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hX]; omega
  have my : (y.setWidth 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hY]; omega
  have hY0 : y.setWidth 32 ≠ 0 := by
    intro h; have := congrArg BitVec.toNat h; rw [hY] at this; simp at this; omega
  have hq : (x.setWidth 32).sdiv (y.setWidth 32) = x.setWidth 32 / y.setWidth 32 := by
    rw [BitVec.sdiv_eq, mx, my]; rfl
  have hqn : (x.setWidth 32 / y.setWidth 32).toNat = x.toNat / y.toNat := by
    rw [BitVec.toNat_udiv, hX, hY]
  have mq : (x.setWidth 32 / y.setWidth 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hqn]
    have := Nat.div_le_self x.toNat y.toNat; omega
  simp only [evalRW, w32, rvDiv, hY0, ite_false, hq]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false mq, BitVec.toNat_setWidth, hqn,
    Nat.mod_eq_of_lt (by have := Nat.div_le_self x.toNat y.toNat; omega)]
  rw [Int.natCast_ediv, hxa, hyb]

theorem hasInt_mul_of {ι : Val} {a b : Word} {e1 e2 z : IExpr} (h1 : HasInt ι a e1)
    (h2 : HasInt ι b e2) (hz : z.eval ι = e1.eval ι * e2.eval ι) : HasInt ι (a * b) z := by
  unfold HasInt at *
  rw [BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul, c64,
    Int.emod_emod_of_dvd _ (Int.dvd_refl _), hz, Int.mul_emod, h1, h2, ← Int.mul_emod]

theorem Fn.symCorners_holds {S : STy} {ι : Val} (hh : ∀ p ∈ S.hyps, p.holds ι) {e1 e2 : IExpr}
    (hm1 : e1.maxVar ≤ S.maxVar) (hm2 : e2.maxVar ≤ S.maxVar) {vs : List Int}
    (hx : setFrom ι (f.freshAt S) vs (f.freshAt S) = e1.eval ι * e2.eval ι) :
    ∀ p ∈ Fn.symCorners S (f.freshAt S) e1 e2, p.holds (setFrom ι (f.freshAt S) vs) := by
  intro c hc
  unfold Fn.symCorners at hc
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.1 hc
  have hz := STy.prodHyps_holds hh hq
  obtain ⟨ab, hab, hc⟩ := List.mem_flatMap.1 hc
  split at hc
  · rename_i hent
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
    obtain ⟨⟨⟨⟨⟨q1, q2⟩, g1⟩, g2⟩, g3⟩, g4⟩ := hent
    have c1 := STy.ent_sound g1 hh
    have c2 := STy.ent_sound g2 hh
    have c3 := STy.ent_sound g3 hh
    have c4 := STy.ent_sound g4 hh
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit, IExpr.eval_add]
      at c1 c2 c3 c4
    have key : ab.1.eval ι * ab.2.eval ι = e1.eval ι * e2.eval ι := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl
      · rfl
      · exact Int.mul_comm _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var, IExpr.eval_lit, hx]
      rw [← key]; exact Int.mul_nonneg c1 c3
    simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var, IExpr.eval_add,
      hx, Fn.eval_setFrom_old (f := f) q1 ι, Fn.eval_setFrom_old (f := f) q2 ι]
    rw [← key, hz]
    generalize ab.1.eval ι = a at c1 c2
    generalize ab.2.eval ι = b at c3 c4
    generalize q.2.1.eval ι = X at c2
    generalize q.2.2.eval ι = Y at c4
    have h1 : a * b ≤ (X - 1) * b := Int.mul_le_mul_of_nonneg_right (by omega) c3
    have h2 : (X - 1) * b ≤ (X - 1) * Y := Int.mul_le_mul_of_nonneg_left c4 (by omega)
    have h3 : (X - 1) * Y = X * Y - Y := by rw [Int.sub_mul, Int.one_mul]
    omega
  · cases hc

theorem Fn.arith2Mul_sound (hprot : ∀ x ∈ f.protectedVars, x < f.fresh) {S S' : STy} {s s' : State}
    {ι : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F) {i : Instr} {rd : Reg}
    (hw : writesReg i = some rd) (hrd : rd ≠ 2) (ha : f.arith2Mul S i = some S')
    (hx : exec i s = some s') :
    ∃ ι', (∀ y : Nat, y < f.fresh → ι' y = ι y) ∧ Inv f T P s0 ι0 S' s' ι' F ∧ s'.pc = s.pc + 4 := by
  cases i with
  | rop op rd' a b =>
    simp only [writesReg, Option.some.injEq] at hw; subst hw
    simp only [exec, Option.some.injEq] at hx; subst hx
    cases op
    case mul =>
      simp only [Fn.arith2Mul] at ha
      cases h1 : S.reg a with
      | none => simp [h1] at ha
      | some e1 =>
      cases h2 : S.reg b with
      | none => simp [h1, h2] at ha
      | some e2 =>
        simp only [h1, h2] at ha
        have k1' := STy.reg_hasInt hI.regs h1
        have k2' := STy.reg_hasInt hI.regs h2
        split at ha
        · rename_i z hpf
          simp only [Option.some.injEq] at ha; subst ha
          exact ⟨ι, fun _ _ => rfl,
            hI.exact hrd (hasInt_mul_of k1' k2' (Fn.prodFor_sound hI.hyps hpf)) _, rfl⟩
        · rename_i hpf
          unfold Fn.mulBound at ha
          split at ha
          · rename_i l1 u1 l2 u2 _ _ _ _
            split at ha
            · rename_i hent
              simp only [Option.some.injEq] at ha; subst ha
              simp only [Bool.and_eq_true] at hent
              obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hent
              have c1 := hI.ent g1
              have c2 := hI.ent g2
              have c3 := hI.ent g3
              have c4 := hI.ent g4
              simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit] at c1 c2 c3 c4
              have hb := corners ⟨c1, c2⟩ ⟨c3, c4⟩
              have k1 := STy.reg_hasInt hI.regs h1
              have k2 := STy.reg_hasInt hI.regs h2
              let vs : List Int := [e1.eval ι * e2.eval ι]
              have hv : setFrom ι (f.freshAt S) vs (f.freshAt S) = e1.eval ι * e2.eval ι := by
                simp [vs, setFrom_x]
              refine hI.fresh4 hprot hrd vs (.var (f.freshAt S)) _ (evalR .mul (s.reg a) (s.reg b))
                (hasInt_mulVal k1 k2 hv) (fun p hp => ?_)
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with (((rfl | rfl) | hp) | rfl) | hp
              · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                  IExpr.eval_lit, hv]; omega
              · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                  IExpr.eval_lit, hv]; omega
              · split at hp
                · rename_i heq; subst heq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
                  simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                    IExpr.eval_lit, hv]
                  exact mul_self_nonneg' _
                · simp at hp
              · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var, hv,
                  Fn.eval_setFrom_old (f := f) (STy.reg_maxVar' h1) ι,
                  Fn.eval_setFrom_old (f := f) (STy.reg_maxVar' h2) ι]
              · exact Fn.symCorners_holds (f := f) hI.hyps (STy.reg_maxVar' h1)
                  (STy.reg_maxVar' h2) hv p hp
            · cases ha
          · cases ha
    case or =>
      simp only [Fn.arith2Mul] at ha
      cases h1 : S.reg a with
      | none => simp [h1] at ha
      | some e1 =>
      cases h2 : S.reg b with
      | none => simp [h1, h2] at ha
      | some e2 =>
        obtain ⟨c2, ts2⟩ := e2
        cases ts2 with
        | nil =>
          simp only [h1, h2] at ha
          have hcI := toNat_of_lit (STy.reg_hasInt hI.regs h2)
          exact Fn.orHigh_sound hprot hI hrd (STy.reg_hasInt hI.regs h1) (STy.reg_maxVar' h1)
            (by omega) ha
        | cons t ts =>
          obtain ⟨c1, ts1⟩ := e1
          cases ts1 with
          | cons t' ts' => simp [h1, h2] at ha
          | nil =>
            simp only [h1, h2] at ha
            have hcI := toNat_of_lit (STy.reg_hasInt hI.regs h1)
            have := Fn.orHigh_sound hprot hI hrd (STy.reg_hasInt hI.regs h2) (STy.reg_maxVar' h2)
              (wc := s.reg a) (by omega) ha
            simp only [evalR]
            rw [BitVec.or_comm]
            exact this
    all_goals simp [Fn.arith2Mul] at ha
  | iop op rd' rs imm =>
    simp only [writesReg, Option.some.injEq] at hw; subst hw
    simp only [exec, Option.some.injEq] at hx; subst hx
    cases op
    case ori =>
      simp only [Fn.arith2Mul] at ha
      cases hr : S.reg rs with
      | none => simp [hr] at ha
      | some e =>
        simp only [hr, Option.bind_some] at ha
        exact Fn.orHigh_sound hprot hI hrd (STy.reg_hasInt hI.regs hr) (STy.reg_maxVar' hr) rfl ha
    all_goals simp [Fn.arith2Mul] at ha
  | rwop op rd' a b =>
    simp only [writesReg, Option.some.injEq] at hw; subst hw
    simp only [exec, Option.some.injEq] at hx; subst hx
    cases op
    case divw =>
      simp only [Fn.arith2Mul] at ha
      cases h1 : S.reg a with
      | none => simp [h1] at ha
      | some e1 =>
      cases h2 : S.reg b with
      | none => simp [h1, h2] at ha
      | some e2 =>
        simp only [h1, h2] at ha
        have k1 := STy.reg_hasInt hI.regs h1
        have k2 := STy.reg_hasInt hI.regs h2
        unfold HasInt at k1 k2
        unfold Fn.divwSmall at ha
        split at ha
        · rename_i hb
          simp only [Bool.and_eq_true] at hb
          have b1 := hI.ent hb.1
          have b2 := hI.ent hb.2
          simp only [Constr.holds, Constr.eval, Constr.lt, Bool.and_eq_true, decide_eq_true_eq,
            IExpr.eval_lit, IExpr.eval_add] at b1 b2
          have hq := divw_small k1 k2 b1.1 (by omega) b2.1 (by omega)
          split at ha
          · rename_i hl
            simp only [Option.some.injEq] at ha; subst ha
            have c := hI.ent hl
            simp only [Constr.holds, Constr.lt, Constr.eval, decide_eq_true_eq, IExpr.eval_add,
              IExpr.eval_lit] at c
            refine ⟨ι, fun _ _ => rfl, hI.exact hrd ?_ _, rfl⟩
            unfold HasInt; simp only [IExpr.eval_lit]
            rw [hq, Int.ediv_eq_zero_of_lt b1.1 (by omega)]
          · split at ha
            · rename_i _ he
              simp only [Option.some.injEq] at ha; subst ha
              have c := hI.ent he
              simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at c
              refine ⟨ι, fun _ _ => rfl, hI.exact hrd ?_ _, rfl⟩
              unfold HasInt; simp only [IExpr.eval_lit]
              rw [hq, c, Int.ediv_self (by omega)]
            · split at ha
              · rename_i _ _ he
                simp only [Option.some.injEq] at ha; subst ha
                have c := hI.ent he
                simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit] at c
                refine ⟨ι, fun _ _ => rfl, hI.exact hrd ?_ _, rfl⟩
                unfold HasInt
                rw [hq, c, Int.ediv_one]
              · cases ha
        · cases ha
    case mulw =>
      simp only [Fn.arith2Mul] at ha
      cases h1 : S.reg a with
      | none => rcases h2 : S.reg b with _ | ⟨c, _ | _⟩ <;> simp [h1, h2] at ha
      | some e1 =>
      cases h2 : S.reg b with
      | none => obtain ⟨c, _ | _⟩ := e1 <;> simp [h1, h2] at ha
      | some e2 =>
        have k1' := STy.reg_hasInt hI.regs h1
        have k2' := STy.reg_hasInt hI.regs h2
        have hmb : (match Fn.prodFor S e1 e2 with
            | some z => some (Fn.word32 S rd' (f.freshAt S) z)
            | none => Fn.mulwBound S rd' (f.freshAt S) e1 e2) = some S' := by
          obtain ⟨c1, ts1⟩ := e1
          obtain ⟨c2, ts2⟩ := e2
          cases ts1 <;> cases ts2 <;> simp only [h1, h2] at ha <;> first | cases ha | exact ha
        split at hmb
        · rename_i z hpf
          simp only [Option.some.injEq] at hmb; subst hmb
          have hz := Fn.prodFor_sound hI.hyps hpf
          unfold HasInt at k1' k2'
          have hm := w32_mul_mod k1' k2'
          simp only [evalRW, w32]
          refine hI.word32' hprot hrd (Fn.prodFor_maxVar hpf) _ ?_
          rw [hz]; exact hm
        · rename_i hpf
          unfold Fn.mulwBound at hmb
          simp only [Option.some.injEq] at hmb; subst hmb
          have k1 := STy.reg_hasInt hI.regs h1
          have k2 := STy.reg_hasInt hI.regs h2
          unfold HasInt at k1 k2
          have hm := w32_mul_mod k1 k2
          generalize hz : (s.reg a).setWidth 32 * (s.reg b).setWidth 32 = z at hm
          have hc := BitVec.toInt_eq_toNat_cond z
          have hl := z.isLt
          have hse : (z.signExtend 64).toInt = z.toInt := BitVec.toInt_signExtend_of_le (by omega)
          let vs : List Int := [e1.eval ι * e2.eval ι, z.toInt]
          have hv0 : setFrom ι (f.freshAt S) vs (f.freshAt S) = e1.eval ι * e2.eval ι := by
            simp [vs, setFrom_x]
          have hv1 : setFrom ι (f.freshAt S) vs (f.freshAt S + 1) = z.toInt := by
            simp [vs, setFrom_x1]
          have hval : evalRW .mulw (s.reg a) (s.reg b) = z.signExtend 64 := by
            simp only [evalRW, w32, hz]
          rw [hval]
          have hvP : HasInt (setFrom ι (f.freshAt S) vs) (z.signExtend 64)
              (.var (f.freshAt S + 1)) := by
            unfold HasInt
            simp only [IExpr.eval_var, hv1]
            have hc' := BitVec.toInt_eq_toNat_cond (z.signExtend 64)
            have hl' := (z.signExtend 64).isLt
            rw [hse] at hc'
            split at hc <;> split at hc' <;> omega
          have hpsP : ∀ p ∈ (Fn.mulCorners S (f.freshAt S) e1 e2 ++
              [.dvd (2 ^ 32) ((IExpr.var (f.freshAt S)).sub (.var (f.freshAt S + 1))),
                .le (.lit (-2 ^ 31)) (.var (f.freshAt S + 1)),
                .lt (.var (f.freshAt S + 1)) (.lit (2 ^ 31)), .mul (.var (f.freshAt S)) e1 e2] ++
                Fn.symCorners S (f.freshAt S) e1 e2),
              p.holds (setFrom ι (f.freshAt S) vs) := by
            intro p hp
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with (hp | (rfl | rfl | rfl | rfl)) | hp
            · exact Fn.mulCorners_holds (f := f) hI.hyps (STy.reg_maxVar' h1) (STy.reg_maxVar' h2)
                hv0 p hp
            · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                IExpr.eval_sub, hv0, hv1]
              split at hc <;> omega
            · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                IExpr.eval_lit, hv1]
              split at hc <;> omega
            · simp only [Constr.holds, Constr.eval, Constr.lt, decide_eq_true_eq,
                IExpr.eval_var, IExpr.eval_lit, IExpr.eval_add, hv1]
              split at hc <;> omega
            · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var, hv0,
                Fn.eval_setFrom_old (f := f) (STy.reg_maxVar' h1) ι,
                Fn.eval_setFrom_old (f := f) (STy.reg_maxVar' h2) ι]
            · exact Fn.symCorners_holds (f := f) hI.hyps (STy.reg_maxVar' h1) (STy.reg_maxVar' h2)
                hv0 p hp
          obtain ⟨ι', g, hinv, hpc⟩ := hI.fresh4 hprot hrd vs (.var (f.freshAt S + 1))
            (Fn.mulCorners S (f.freshAt S) e1 e2 ++
              [.dvd (2 ^ 32) ((IExpr.var (f.freshAt S)).sub (.var (f.freshAt S + 1))),
                .le (.lit (-2 ^ 31)) (.var (f.freshAt S + 1)),
                .lt (.var (f.freshAt S + 1)) (.lit (2 ^ 31)), .mul (.var (f.freshAt S)) e1 e2] ++
                Fn.symCorners S (f.freshAt S) e1 e2) (z.signExtend 64) hvP hpsP
          refine ⟨ι', g, ?_, hpc⟩
          split
          · rename_i hr
            refine ⟨?_, hinv.regs, hinv.prot, hinv.valid, hinv.sep, hinv.stack, hinv.perm,
              hinv.ids, hinv.sp, hinv.live, hinv.depth, hinv.slots, hinv.stackW, hinv.spAl,
              hinv.stackLe⟩
            intro p hp
            rcases List.mem_append.1 hp with hp | hp
            · simp only [List.mem_singleton] at hp; subst hp
              have r := STy.ent_sound hr hinv.hyps
              have fd := hinv.facts
                (.dvd (2 ^ 32) ((IExpr.var (f.freshAt S)).sub (.var (f.freshAt S + 1))))
                (by simp [STy.addFacts])
              have fl := hinv.facts (.le (.lit (-2 ^ 31)) (.var (f.freshAt S + 1)))
                (by simp [STy.addFacts])
              have fu := hinv.facts (.lt (.var (f.freshAt S + 1)) (.lit (2 ^ 31)))
                (by simp [STy.addFacts])
              simp only [Constr.holds, Constr.eval, Constr.lt, decide_eq_true_eq, Bool.and_eq_true,
                IExpr.eval_var, IExpr.eval_lit, IExpr.eval_add, IExpr.eval_sub] at r fd fl fu ⊢
              omega
            · exact hinv.facts p hp
          · exact hinv
    all_goals simp [Fn.arith2Mul] at ha
  | _ => simp [Fn.arith2Mul] at ha

end NoCompiler.Typed
