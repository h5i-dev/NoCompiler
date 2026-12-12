import Person.Conv.FastPath.Left.VisitCheck
import Person.Conv.Arithmetic.LeftVisit

/-! The L table's entries, by hand. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

theorem fact_of {fs : List Tm} {ρ : Env} (h : (factsPath fs).Holds ρ) {f : Tm} (hf : f ∈ fs) :
    f.B ρ = true := by
  have := h _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  rw [← norm_B, litOf_B, this]; simp

theorem memL (f : Tm) (h : (f ∈ SL.C.facts) = True := by native_decide) : f ∈ SL.C.facts := by
  rw [h]; trivial

/-- What the head facts give, as words. -/
theorem headL {ρ : Env} (hP : P0L.Holds ρ) :
    ρ.w 32 = 0 ∧ (ρ.w 33).toNat < (ρ.w 3).toNat ∧ (ρ.w 34).toNat < (ρ.w 4).toNat ∧
    (ρ.w 35).toNat < (ρ.w 30).toNat ∧ (ρ.w 3).toNat ≤ 128 ∧ (ρ.w 4).toNat ≤ 128 ∧ (ρ.w 30).toNat ≤ 256 ∧
    ((ρ.w 29).toNat + (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat) % 2 ^ 64 ≤ (ρ.w 2).toNat ∧
    (ρ.w 2).toNat < 2 ^ 60 := by
  have g := fun f (hf : f ∈ SL.C.facts) => fact_of hP hf
  have a0 := g _ (memL (.br .beq (.var 32) (.lit 0x0#64)))
  have a1 := g _ (memL (.br .bltu (.var 33) (.var 3)))
  have a2 := g _ (memL (.br .bltu (.var 34) (.var 4)))
  have a3 := g _ (memL (.br .bltu (.var 35) (.var 30)))
  have a4 := g _ (memL (.bnot (.br .bltu (.lit 0x80#64) (.var 3))))
  have a5 := g _ (memL (.bnot (.br .bltu (.lit 0x80#64) (.var 4))))
  have a6 := g _ (memL (.bnot (.br .bltu (.lit 0x100#64) (.var 30))))
  have a7 := g _ (memL (.bnot (.br .bltu (.var 2) (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))))))
  have a8 := g _ (memL (.br .bltu (.var 2) (.lit 0x1000000000000000#64)))
  simp [Tm.B, Tm.eval, evalR, evalBr, BitVec.ult, decide_eq_true_eq] at a0 a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨a0, of_decide_eq_true a1, of_decide_eq_true a2, of_decide_eq_true a3, a4, a5, a6, a7, a8⟩

theorem zL' : ConvReorder.BCI.R.left.zone = 0 ∧ ConvReorder.BCI.R.left.zoneHi = 2384 ∧
    ConvReorder.BCI.R.left.cells.length = 1 ∧ NoCompiler.ISA.RV64.Rel.Lowered.isa.sp = 2 := by native_decide

theorem tabL_ok : TabOk tabL := by
  intro e he ρ hP
  simp only [tabL, csL_eq, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨z0, z1, z2, zsp⟩ := zL'
  rcases he with rfl | rfl | rfl | rfl
  · simp only; rw [norm_B, NLemma.ltT_B, oT_eq, lT_eq]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, -, -⟩ := headL hP
    simp only [Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, decide_eq_true_eq]
    exact decide_eq_true (NestArith.cellL _ _ _ _ _ _ _ _ h0 (BitVec.lt_def.2 h1) (BitVec.lt_def.2 h2) (BitVec.lt_def.2 h3)
      (BitVec.le_def.2 (by simpa using h4)) (BitVec.le_def.2 (by simpa using h5))
      (BitVec.le_def.2 (by simpa using h6))).1
  · simp only; rw [norm_B, NLemma.leT_B]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := headL hP
    have c := NestArith.cellL (ρ.w 29) _ _ _ _ _ _ _ h0 (BitVec.lt_def.2 h1) (BitVec.lt_def.2 h2)
      (BitVec.lt_def.2 h3) (BitVec.le_def.2 (by simpa using h4)) (BitVec.le_def.2 (by simpa using h5))
      (BitVec.le_def.2 (by simpa using h6))
    simp only [Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, decide_eq_true_eq, z0, z1, zsp]
    generalize hX : ρ.w 29 + ((ρ.w 32 * ρ.w 3 + ρ.w 33) * ρ.w 4 + ρ.w 34) * ρ.w 30 + ρ.w 35 = X at c ⊢
    have hb := NestArith.hwod (H := (ρ.w 3).toNat) (W := (ρ.w 4).toNat) (OD := (ρ.w 30).toNat) h4 h5 h6
    have hd : (X - ρ.w 29).toNat < (ρ.w 3).toNat * (ρ.w 4).toNat * (ρ.w 30).toNat := c.2.1 ▸ c.1
    have hx : X.toNat = ((ρ.w 29).toNat + (X - ρ.w 29).toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub]; have := X.isLt; have := (ρ.w 29).isLt; omega
    rw [BitVec.toNat_sub, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := (ρ.w 2).isLt; have := X.isLt; have := (ρ.w 29).isLt
    omega
  · simp only; rw [norm_B, eqT_B, NL_eq, lT_eq]
    simp [Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, z2]
  · simp only; rw [norm_B, eqT_B]
    have hl := hP (eqT rAL (Tm.shift limT rAL), false) (by simp [P2L])
    rw [eqT_B, rAL_eq] at hl
    simp only [Tm.shift, zL.2.2.2] at hl ⊢
    simp only [Tm.W_rop, Tm.W_var, Tm.W_lit, evalR] at hl ⊢
    simp only [beq_eq_false_iff_ne, ne_eq] at hl ⊢
    intro e; apply hl
    simp only [BitVec.add_assoc] at e
    have := congrArg (· - ρ.w 29) e
    simpa using this

end Person.ConvNest
