import Person.Conv.FastPath.Right.VisitCheck
import Person.Conv.FastPath.Left.VisitTable
import Person.Conv.Arithmetic.RightVisit

/-! The R table's entries, by hand. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

theorem memR (f : Tm) (h : (f ∈ SR.C.facts) = True := by native_decide) : f ∈ SR.C.facts := by
  rw [h]; trivial

def c0R : Tm := .rop .add (.rop .add (.rop .add (.rop .add (.var 29) (.rop .mul (.var 40) (.var 30)))
  (.rop .mul (.lit 2#64) (.var 39))) (.lit 1#64)) (.rop .mul (.lit 0xffffffffffffffff#64) (.lit 1#64))
def c1R : Tm := .rop .add (.rop .add (.rop .add (.var 29) (.rop .mul (.var 40) (.var 30)))
  (.rop .mul (.lit 2#64) (.var 39))) (.lit 1#64)
theorem csR_eq : csR = [c0R, c1R] := by native_decide
theorem NR_eq : SR.sT Person.Conv.FastPath.Reorder.LevelDecision.decV SR.N = .rop .mul (.rwop .srlw (.var 30) (.lit 1#64)) (.var 41) := by
  native_decide
theorem rAR_eq : rAR = .rop .add (.rop .add (.rop .mul (.var 39) (.var 41)) (.var 41))
    (.rop .mul (.lit 0xffffffffffffffff#64) (.rop .sub (.var 41) (.var 40))) := by native_decide
theorem zR' : ConvReorder.BCI.R.right.zone = 0 ∧ ConvReorder.BCI.R.right.zoneHi = 2384 := by native_decide
theorem zR : SR.zone = 0 ∧ SR.zoneHi = 2384 ∧ SR.cells.length = 2 ∧ NoCompiler.ISA.RV64.Rel.Lowered.isa.sp = 2 := by native_decide

/-- R's head facts, as numbers. -/
theorem headR {ρ : Env} (hP : P0R.Holds ρ) :
    (ρ.w 40).toNat < (ρ.w 41).toNat ∧ (ρ.w 39).toNat < 128 ∧ 2 * (ρ.w 39).toNat + 1 < (ρ.w 30).toNat ∧
    ρ.w 30 &&& 1#64 = 0#64 ∧ ρ.w 41 = ρ.w 3 * ρ.w 4 ∧
    (ρ.w 3).toNat ≤ 128 ∧ (ρ.w 4).toNat ≤ 128 ∧ (ρ.w 30).toNat ≤ 256 ∧
    ((ρ.w 29).toNat + (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat) % 2 ^ 64 ≤ (ρ.w 2).toNat ∧
    (ρ.w 2).toNat < 2 ^ 60 := by
  have g := fun f (hf : f ∈ SR.C.facts) => fact_of hP hf
  have a0 := g _ (memR (.br .bltu (.var 40) (.var 41)))
  have aj := g _ (memR (.br .bltu (.var 39) (.lit 0x80#64)))
  have a1 := g _ (memR (.br .bltu (.rop .add (.rop .mul (.lit 0x2#64) (.var 39)) (.lit 0x1#64)) (.var 30)))
  have a2 := g _ (memR (.br .beq (.rop .and (.var 30) (.lit 0x1#64)) (.lit 0x0#64)))
  have a3 := g _ (memR (.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))))
  have a4 := g _ (memR (.bnot (.br .bltu (.lit 0x80#64) (.var 3))))
  have a5 := g _ (memR (.bnot (.br .bltu (.lit 0x80#64) (.var 4))))
  have a6 := g _ (memR (.bnot (.br .bltu (.lit 0x100#64) (.var 30))))
  have a7 := g _ (memR (.bnot (.br .bltu (.var 2) (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))))))
  have a8 := g _ (memR (.br .bltu (.var 2) (.lit 0x1000000000000000#64)))
  simp [Tm.B, Tm.eval, evalR, evalBr, BitVec.ult] at a0 aj a1 a2 a3 a4 a5 a6 a7 a8
  refine ⟨of_decide_eq_true a0, by omega, by omega, a2, a3, a4, a5, a6, a7, a8⟩

/-- A cell's offset from `O`: `p·OD + 2j (+1)`, exactly. -/
theorem offR {ρ : Env} (hP : P0R.Holds ρ) :
    (ρ.w 40 * ρ.w 30).toNat = (ρ.w 40).toNat * (ρ.w 30).toNat ∧
    (ρ.w 40).toNat * (ρ.w 30).toNat + 2 * (ρ.w 39).toNat + 1 < (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat ∧
    (ρ.w 3 * ρ.w 4 * ρ.w 30).toNat = (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat ∧
    (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat ≤ 2 ^ 22 := by
  obtain ⟨h0, hj, h1, -, h3, h4, h5, h6, -, -⟩ := headR hP
  have hP' : (ρ.w 41).toNat = (ρ.w 3).toNat * (ρ.w 4).toNat := by
    rw [h3, BitVec.toNat_mul, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul h4 h5; omega)]
  have hb := NestArith.hwod h4 h5 h6
  have r := NestArith.rowR (x := 2 * (ρ.w 39).toNat + 1) (OD := (ρ.w 30).toNat) h0 h1
  rw [hP'] at r
  have hpo : (ρ.w 40).toNat * (ρ.w 30).toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul_right (ρ.w 30).toNat (Nat.le_of_lt h0); rw [hP'] at this; omega
  refine ⟨by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hpo], r, ?_, hb⟩
  have q1 : (ρ.w 3).toNat * (ρ.w 4).toNat < 2 ^ 64 := by have := Nat.mul_le_mul h4 h5; omega
  have q2 : (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat < 2 ^ 64 := by omega
  simp only [BitVec.toNat_mul]; rw [Nat.mod_eq_of_lt q1, Nat.mod_eq_of_lt q2]


theorem memPf (f : Tm) (h : (f ∈ pfR) = True := by native_decide) : f ∈ pfR := by rw [h]; trivial

/-- What one valuation of two visits (`P2R`) gives: both visits' indices, the same `P`. -/
theorem twoR {ρ : Env} (hP : P2R.Holds ρ) :
    (ρ.w 40).toNat < (ρ.w 41).toNat ∧ (ρ.w 39).toNat < 128 ∧ 2 * (ρ.w 39).toNat + 1 < (ρ.w 30).toNat ∧
    (ρ.w 104).toNat < (ρ.w 105).toNat ∧ (ρ.w 103).toNat < 128 ∧ 2 * (ρ.w 103).toNat + 1 < (ρ.w 30).toNat ∧
    ρ.w 41 = ρ.w 3 * ρ.w 4 ∧ ρ.w 105 = ρ.w 3 * ρ.w 4 ∧
    (ρ.w 3).toNat ≤ 128 ∧ (ρ.w 4).toNat ≤ 128 ∧ (ρ.w 30).toNat ≤ 256 ∧
    (eqT rAR (Tm.shift limT rAR)).B ρ = false := by
  have hA : (factsPath pfR).Holds ρ := fun q hq => hP q (List.mem_append_left _ (List.mem_append_left _ hq))
  have hB : (factsPath (pfR.map (Tm.shift limT))).Holds ρ :=
    fun q hq => hP q (List.mem_append_left _ (List.mem_append_right _ hq))
  have hl := hP (eqT rAR (Tm.shift limT rAR), false) (List.mem_append_right _ (List.mem_singleton.2 rfl))
  have g := fun f (hf : f ∈ pfR) => fact_of hA hf
  have g' := fun f (hf : f ∈ pfR) => fact_of hB (List.mem_map_of_mem hf)
  have l := zL.2.2.2
  have a0 := g _ (memPf (.br .bltu (.var 40) (.var 41)))
  have aj := g _ (memPf (.br .bltu (.var 39) (.lit 0x80#64)))
  have a1 := g _ (memPf (.br .bltu (.rop .add (.rop .mul (.lit 0x2#64) (.var 39)) (.lit 0x1#64)) (.var 30)))
  have a3 := g _ (memPf (.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))))
  have b0 := g' _ (memPf (.br .bltu (.var 40) (.var 41)))
  have bj := g' _ (memPf (.br .bltu (.var 39) (.lit 0x80#64)))
  have b1 := g' _ (memPf (.br .bltu (.rop .add (.rop .mul (.lit 0x2#64) (.var 39)) (.lit 0x1#64)) (.var 30)))
  have b3 := g' _ (memPf (.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))))
  have a4 := g _ (memPf (.bnot (.br .bltu (.lit 0x80#64) (.var 3))))
  have a5 := g _ (memPf (.bnot (.br .bltu (.lit 0x80#64) (.var 4))))
  have a6 := g _ (memPf (.bnot (.br .bltu (.lit 0x100#64) (.var 30))))
  simp [Tm.B, Tm.eval, evalR, evalBr, BitVec.ult, Tm.shift, l] at a0 aj a1 a3 b0 bj b1 b3 a4 a5 a6
  refine ⟨of_decide_eq_true a0, by omega, by omega, of_decide_eq_true b0, by omega, by omega, a3, b3, a4, a5, a6, hl⟩

theorem tabR_ok : TabOk tabR := by
  intro e he ρ hP
  simp only [tabR, csR_eq, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨z0, z1, z2, zsp⟩ := zR
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only
  · rw [norm_B, NLemma.ltT_B, oT_eq, lT_eq]
    obtain ⟨hq, hr, hX, hb⟩ := offR hP
    obtain ⟨-, hj, -⟩ := headR hP
    clear hP
    simp only [c0R, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR]
    apply decide_eq_true
    generalize ρ.w 40 * ρ.w 30 = q at hq ⊢
    generalize ρ.w 3 * ρ.w 4 * ρ.w 30 = X at hX ⊢
    generalize (ρ.w 40).toNat * (ρ.w 30).toNat = a at hq hr
    generalize (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat = n at hr hX hb
    bv_omega
  · rw [norm_B, NLemma.ltT_B, oT_eq, lT_eq]
    obtain ⟨hq, hr, hX, hb⟩ := offR hP
    obtain ⟨-, hj, -⟩ := headR hP
    clear hP
    simp only [c1R, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR]
    apply decide_eq_true
    generalize ρ.w 40 * ρ.w 30 = q at hq ⊢
    generalize ρ.w 3 * ρ.w 4 * ρ.w 30 = X at hX ⊢
    generalize (ρ.w 40).toNat * (ρ.w 30).toNat = a at hq hr
    generalize (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat = n at hr hX hb
    bv_omega
  · rw [norm_B, NLemma.leT_B]
    obtain ⟨hq, hr, hX, hb⟩ := offR hP
    obtain ⟨-, hj, -, -, -, -, -, -, h7, h8⟩ := headR hP
    clear hP
    simp only [c0R, zR'.1, zR'.2, zsp, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR]
    apply decide_eq_true
    have hd : (ρ.w 29 + ρ.w 40 * ρ.w 30 + 2#64 * ρ.w 39 + 1#64 + 0xffffffffffffffff#64 * 1#64 - ρ.w 29).toNat < (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat := by
      generalize ρ.w 40 * ρ.w 30 = q at hq ⊢
      generalize (ρ.w 40).toNat * (ρ.w 30).toNat = a at hq hr
      generalize (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat = n at hr hb ⊢
      bv_omega
    generalize ρ.w 29 + ρ.w 40 * ρ.w 30 + 2#64 * ρ.w 39 + 1#64 + 0xffffffffffffffff#64 * 1#64 = X at hd ⊢
    generalize (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat = n at hd hb h7
    have hx : X.toNat = ((ρ.w 29).toNat + (X - ρ.w 29).toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub]; have := X.isLt; have := (ρ.w 29).isLt; omega
    rw [BitVec.toNat_sub, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := (ρ.w 2).isLt; have := X.isLt; have := (ρ.w 29).isLt
    omega
  · rw [norm_B, NLemma.leT_B]
    obtain ⟨hq, hr, hX, hb⟩ := offR hP
    obtain ⟨-, hj, -, -, -, -, -, -, h7, h8⟩ := headR hP
    clear hP
    simp only [c1R, zR'.1, zR'.2, zsp, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR]
    apply decide_eq_true
    have hd : (ρ.w 29 + ρ.w 40 * ρ.w 30 + 2#64 * ρ.w 39 + 1#64 - ρ.w 29).toNat < (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat := by
      generalize ρ.w 40 * ρ.w 30 = q at hq ⊢
      generalize (ρ.w 40).toNat * (ρ.w 30).toNat = a at hq hr
      generalize (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat = n at hr hb ⊢
      bv_omega
    generalize ρ.w 29 + ρ.w 40 * ρ.w 30 + 2#64 * ρ.w 39 + 1#64 = X at hd ⊢
    generalize (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat = n at hd hb h7
    have hx : X.toNat = ((ρ.w 29).toNat + (X - ρ.w 29).toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub]; have := X.isLt; have := (ρ.w 29).isLt; omega
    rw [BitVec.toNat_sub, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := (ρ.w 2).isLt; have := X.isLt; have := (ρ.w 29).isLt
    omega
  · rw [norm_B, eqT_B, NR_eq, lT_eq]
    obtain ⟨-, -, -, he, h3, -, -, h6, -, -⟩ := headR hP
    clear hP
    simp only [z2, Tm.W_rop, Tm.W_var, Tm.W_lit, Tm.W_rwop, evalR, beq_iff_eq]
    have e := (NestArith.srlw_half (ρ.w 30) h6 he).1
    rw [h3]
    generalize evalRW .srlw (ρ.w 30) 1#64 = s at e ⊢
    rw [← e]
    show s * (ρ.w 3 * ρ.w 4) * 2#64 = ρ.w 3 * ρ.w 4 * (s * 2#64)
    ac_rfl
  · rw [norm_B, NLemma.leT_B, NR_eq]
    obtain ⟨-, -, -, he, h3, h4, h5, h6, -, -⟩ := headR hP
    clear hP
    simp only [z2, Tm.W_rop, Tm.W_var, Tm.W_lit, Tm.W_rwop, evalR]
    apply decide_eq_true
    have e := (NestArith.srlw_half (ρ.w 30) h6 he).2
    have hP' : (ρ.w 41).toNat ≤ 16384 := by
      rw [h3, BitVec.toNat_mul, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul h4 h5; omega)]
      have := Nat.mul_le_mul h4 h5; omega
    generalize evalRW .srlw (ρ.w 30) 1#64 = s at e ⊢
    have hs : s.toNat ≤ 128 := by omega
    have := Nat.mul_le_mul hs hP'
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    simp; omega
  all_goals (
    rw [norm_B, eqT_B]
    obtain ⟨p0, j0, x0, p1, j1, x1, hPa, hPb, h4, h5, h6, hl⟩ := twoR hP
    clear hP
    rw [eqT_B, rAR_eq] at hl
    have l := zL.2.2.2
    simp only [c0R, c1R, Tm.shift, l, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd, Tm.W_rop, Tm.W_var,
      Tm.W_lit, evalR, beq_eq_false_iff_ne, ne_eq] at hl ⊢
    intro e; apply hl
    have hHW : (ρ.w 3 * ρ.w 4).toNat = (ρ.w 3).toNat * (ρ.w 4).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul h4 h5; omega)]
    have hhw : (ρ.w 3).toNat * (ρ.w 4).toNat ≤ 16384 := by have := Nat.mul_le_mul h4 h5; omega
    have pa : (ρ.w 40).toNat * (ρ.w 30).toNat ≤ 2 ^ 22 := by
      have pP : (ρ.w 41).toNat = (ρ.w 3).toNat * (ρ.w 4).toNat := by rw [hPa]; exact hHW
      have := Nat.mul_le_mul (Nat.le_of_lt (by omega : (ρ.w 40).toNat < (ρ.w 3).toNat * (ρ.w 4).toNat)) h6
      omega
    have pb : (ρ.w 104).toNat * (ρ.w 30).toNat ≤ 2 ^ 22 := by
      have pP : (ρ.w 105).toNat = (ρ.w 3).toNat * (ρ.w 4).toNat := by rw [hPb]; exact hHW
      have := Nat.mul_le_mul (Nat.le_of_lt (by omega : (ρ.w 104).toNat < (ρ.w 3).toNat * (ρ.w 4).toNat)) h6
      omega
    have qa := NestArith.mulN' (ρ.w 40) (ρ.w 30) (by omega)
    have qb := NestArith.mulN' (ρ.w 104) (ρ.w 30) (by omega)
    try simp only [NestArith.c0form] at e
    have eN := NestArith.offEq _ _ _ _ _ _ _ _ _ qa qb (by omega) (by omega) j0 j1 (by simp) (by simp) e
    try simp only [BitVec.toNat_ofNat] at eN
    have hpj : (ρ.w 40).toNat = (ρ.w 104).toNat ∧ (ρ.w 39).toNat = (ρ.w 103).toNat := by
      exact NestArith.blk2 (by omega) (by omega) x0 x1 eN
    have ep : ρ.w 40 = ρ.w 104 := BitVec.eq_of_toNat_eq hpj.1
    have ej : ρ.w 39 = ρ.w 103 := BitVec.eq_of_toNat_eq hpj.2
    rw [ep, ej, hPa, hPb])

end Person.ConvNest
