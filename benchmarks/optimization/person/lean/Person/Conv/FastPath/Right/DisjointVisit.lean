import Person.Conv.FastPath.Prelude.FirstCellLayout

/-! Decoder rows for the right visit that use coordinates and count
bounds independently of where the output is allocated. -/
namespace Person.Conv.FastPath.Right.DisjointVisit
open Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.Conv.FastPath.Right.OutputZoneRows (coordinate coordinateFacts gapRows gapRows_ok)

private def even : Tm := .br .beq (.rop .and (.var 30) (.lit 1)) (.lit 0)
private def coreFacts : List Tm := coordinateFacts ++ [even]
private def corePath := factsPath coreFacts
private def pairPath := corePath ++ factsPath (coreFacts.map (Tm.shift limT)) ++
  [(eqT rAR (Tm.shift limT rAR), false)]

private theorem coordinatePath {ρ : Env} (h : corePath.Holds ρ) :
    (factsPath coordinateFacts).Holds ρ := fun q hq =>
  h q (by simpa only [corePath, coreFacts, factsPath, List.map_append] using
    List.mem_append_left (factsPath [even]) hq)

private theorem dimensions {ρ : Env} (h : corePath.Holds ρ) :
    ρ.w 30 &&& 1#64 = 0#64 ∧ ρ.w 41 = ρ.w 3 * ρ.w 4 ∧
    (ρ.w 3).toNat ≤ 128 ∧ (ρ.w 4).toNat ≤ 128 ∧ (ρ.w 30).toNat ≤ 256 := by
  have e := fact_of h (show even ∈ coreFacts by decide +kernel)
  have dims := fact_of h (show eqT (.var 41) (.rop .mul (.var 3) (.var 4)) ∈ coreFacts by decide +kernel)
  have height := fact_of h (show NLemma.leT (.var 3) (.lit 128) ∈ coreFacts by decide +kernel)
  have width := fact_of h (show NLemma.leT (.var 4) (.lit 128) ∈ coreFacts by decide +kernel)
  have channels := fact_of h (show NLemma.leT (.var 30) (.lit 256) ∈ coreFacts by decide +kernel)
  simp only [even, Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, evalBr, beq_iff_eq] at e
  simp only [eqT_B, Tm.W_rop, Tm.W_var, evalR, beq_iff_eq] at dims
  simp only [NLemma.leT_B, Tm.W_var, Tm.W_lit] at height width channels
  exact ⟨e, dims, of_decide_eq_true height, of_decide_eq_true width, of_decide_eq_true channels⟩

private theorem twoVisits {ρ : Env} (hP : pairPath.Holds ρ) :
    (ρ.w 40).toNat < (ρ.w 41).toNat ∧ (ρ.w 39).toNat < 128 ∧ 2 * (ρ.w 39).toNat + 1 < (ρ.w 30).toNat ∧
    (ρ.w 104).toNat < (ρ.w 105).toNat ∧ (ρ.w 103).toNat < 128 ∧ 2 * (ρ.w 103).toNat + 1 < (ρ.w 30).toNat ∧
    ρ.w 41 = ρ.w 3 * ρ.w 4 ∧ ρ.w 105 = ρ.w 3 * ρ.w 4 ∧
    (ρ.w 3).toNat ≤ 128 ∧ (ρ.w 4).toNat ≤ 128 ∧ (ρ.w 30).toNat ≤ 256 ∧
    (eqT rAR (Tm.shift limT rAR)).B ρ = false := by
  have hA : (factsPath coreFacts).Holds ρ := fun q hq => hP q (List.mem_append_left _ (List.mem_append_left _ hq))
  have hB : (factsPath (coreFacts.map (Tm.shift limT))).Holds ρ :=
    fun q hq => hP q (List.mem_append_left _ (List.mem_append_right _ hq))
  have hl := hP (eqT rAR (Tm.shift limT rAR), false) (List.mem_append_right _ (List.mem_singleton.2 rfl))
  have g := fun f (hf : f ∈ coreFacts) => fact_of hA hf
  have g' := fun f (hf : f ∈ coreFacts) => fact_of hB (List.mem_map_of_mem hf)
  have l := zL.2.2.2
  have a0 := g _ (show (.br .bltu (.var 40) (.var 41)) ∈ coreFacts by decide +kernel)
  have aj := g _ (show (.br .bltu (.var 39) (.lit 0x80#64)) ∈ coreFacts by decide +kernel)
  have a1 := g _ (show (.br .bltu (.rop .add (.rop .mul (.lit 0x2#64) (.var 39)) (.lit 0x1#64)) (.var 30)) ∈ coreFacts by decide +kernel)
  have a3 := g _ (show (.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))) ∈ coreFacts by decide +kernel)
  have b0 := g' _ (show (.br .bltu (.var 40) (.var 41)) ∈ coreFacts by decide +kernel)
  have bj := g' _ (show (.br .bltu (.var 39) (.lit 0x80#64)) ∈ coreFacts by decide +kernel)
  have b1 := g' _ (show (.br .bltu (.rop .add (.rop .mul (.lit 0x2#64) (.var 39)) (.lit 0x1#64)) (.var 30)) ∈ coreFacts by decide +kernel)
  have b3 := g' _ (show (.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))) ∈ coreFacts by decide +kernel)
  obtain ⟨_, _, a4, a5, a6⟩ := dimensions hA
  simp [Tm.B, Tm.eval, evalR, evalBr, BitVec.ult, Tm.shift, l] at a0 aj a1 a3 b0 bj b1 b3
  refine ⟨of_decide_eq_true a0, by omega, by omega, of_decide_eq_true b0, by omega, by omega, a3, b3, a4, a5, a6, hl⟩

private def ownRows : List (Path × Tm × Bool) :=
  [(corePath, norm (NLemma.ltT (.rop .sub c0R oT) lT), true),
   (corePath, norm (NLemma.ltT (.rop .sub c1R oT) lT), true),
   (corePath, norm (eqT (.rop .mul (SR.sT Person.Conv.FastPath.Reorder.LevelDecision.decV SR.N) (.lit 2)) lT), true),
   (corePath, norm (NLemma.leT (SR.sT Person.Conv.FastPath.Reorder.LevelDecision.decV SR.N) (.lit 0x7fffffffffffffff#64)), true)]

theorem cells_in_output {ρ : Env} (coords : (factsPath coordinateFacts).Holds ρ) :
    ∀ c ∈ [c0R, c1R], (⟨oT.W ρ, (lT.W ρ).toNat⟩ : Region).mem (c.W ρ) := by
  intro c member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  all_goals
    have ⟨pixel, offset⟩ := coordinate coords
    change (_ - oT.W ρ).toNat < (lT.W ρ).toNat
    simp only [c0R, c1R, oT_eq, lT_eq, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR]
    generalize ρ.w 40 * ρ.w 30 = q at pixel ⊢
    generalize (ρ.w 40).toNat * (ρ.w 30).toNat = a at pixel offset
    generalize (ρ.w 3 * ρ.w 4 * ρ.w 30).toNat = n at offset ⊢
    bv_omega

/-- A source byte disjoint from the output and scratch misses every
store of the cell, regardless of the order of the three regions. -/
theorem read_misses_stores {ρ : Env} {a : Word} {read : Region}
    (coords : (factsPath coordinateFacts).Holds ρ)
    (inRead : read.mem a)
    (outSeparate : ∀ x, read.mem x → ¬ (⟨oT.W ρ, (lT.W ρ).toNat⟩ : Region).mem x)
    (scratchSeparate : ∀ x, read.mem x → ¬ (zoneR (ρ.w 2) 0 136).mem x) :
    ¬ (zoneR (ρ.w 2) 0 136).mem a ∧ ∀ c ∈ [c0R, c1R], c.W ρ ≠ a := by
  refine ⟨scratchSeparate a inRead, ?_⟩
  intro c member equal
  have cell := cells_in_output coords c member
  rw [equal] at cell
  exact outSeparate a inRead cell

private theorem ownRows_ok : TabOk ownRows := by
  intro e he ρ hP
  simp only [ownRows, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · rw [norm_B, NLemma.ltT_B]
    exact decide_eq_true (cells_in_output (coordinatePath hP) _ (by decide +kernel))
  · rw [norm_B, NLemma.ltT_B]
    exact decide_eq_true (cells_in_output (coordinatePath hP) _ (by decide +kernel))
  · rw [norm_B, eqT_B, NR_eq, lT_eq]
    obtain ⟨he, h3, h4, h5, h6⟩ := dimensions hP
    simp only [ Tm.W_rop, Tm.W_var, Tm.W_lit, Tm.W_rwop, evalR, beq_iff_eq]
    have e := (NestArith.srlw_half (ρ.w 30) h6 he).1
    rw [h3]
    generalize evalRW .srlw (ρ.w 30) 1#64 = s at e ⊢
    rw [← e]
    show s * (ρ.w 3 * ρ.w 4) * 2#64 = ρ.w 3 * ρ.w 4 * (s * 2#64)
    ac_rfl
  · rw [norm_B, NLemma.leT_B, NR_eq]
    obtain ⟨he, h3, h4, h5, h6⟩ := dimensions hP
    simp only [ Tm.W_rop, Tm.W_var, Tm.W_lit, Tm.W_rwop, evalR]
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

private def crossRows : List (Path × Tm × Bool) :=
  [c0R, c1R].flatMap (fun a => [c0R, c1R].map fun b =>
    (pairPath, norm (eqT a (Tm.shift limT b)), false))

private theorem crossRows_ok : TabOk crossRows := by
  intro e he ρ hP
  simp only [crossRows, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals (
    rw [norm_B, eqT_B]
    obtain ⟨p0, j0, x0, p1, j1, x1, hPa, hPb, h4, h5, h6, hl⟩ := twoVisits hP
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


def rows := ownRows ++ gapRows ++ crossRows

theorem rows_ok : TabOk rows := by
  intro row member
  rcases List.mem_append.mp member with localRows | crossVisit
  · rcases List.mem_append.mp localRows with own | gap
    · exact ownRows_ok row own
    · exact gapRows_ok row gap
  · exact crossRows_ok row crossVisit

def dec := decTabSub rows Person.Conv.FastPath.Reorder.LevelDecision.decV

theorem dec_sound : DecSound dec :=
  decTabSub_sound rows_ok Person.Conv.FastPath.Reorder.LevelDecision.decV_sound

/-- The same visit checker accepts the candidate's disjoint-layout cut. -/
theorem visit_checked : Person.Conv.FastPath.Prelude.FirstCellLayout.spec.visitOk NoCompiler.ISA.RV64.Rel.Lowered.isa dec
    Person.ConvReorder.BCI.R.out Person.ConvReorder.BCI.R.len Person.ConvReorder.BCI.R.lim = true := by
  decide +kernel

#print axioms visit_checked
#print axioms rows_ok
end Person.Conv.FastPath.Right.DisjointVisit
