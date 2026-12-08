import Person.Nest.TabLOk

/-! `hNL`: L's nest has a visit (`0 < N`), from the head facts `1 ≤ H, W`, `2 ≤ OD`. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem headL1 {ρ : Env} (hP : P0L.Holds ρ) :
    1 ≤ (ρ.w 3).toNat ∧ 1 ≤ (ρ.w 4).toNat ∧ 2 ≤ (ρ.w 30).toNat := by
  have g := fun f (hf : f ∈ SL.C.facts) => fact_of hP hf
  have a0 := g _ (memL (.bnot (.br .bltu (.var 3) (.lit 0x1#64))))
  have a1 := g _ (memL (.bnot (.br .bltu (.var 4) (.lit 0x1#64))))
  have a2 := g _ (memL (.bnot (.br .bltu (.var 30) (.lit 0x2#64))))
  simp [Tm.B, Tm.eval, evalR, evalBr, BitVec.ult] at a0 a1 a2
  exact ⟨by omega, by omega, by omega⟩

theorem SL_wf : SL.C.wf = true ∧ SL.C.retL = false ∧ SL.N.regsOk true = true := by native_decide

theorem hNL : ∀ w0 N u0, Person.ConvReorder.BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 → 0 < N := by
  intro w0 N u0 h
  have h' : SL.Inv Lowered.mach Lowered.isa w0 N 0 u0 := h
  obtain ⟨hwf, hretL, hNk⟩ := SL_wf
  obtain ⟨ρ, hrep, hP0, -, -, -, hN⟩ := inv_start hwf hretL h'
  have e : (SL.sT Person.LevelDec.decV SL.N).W (startEnv (M := Lowered.mach) ρ u0 u0) =
      SL.N.eval (Lowered.mach.reg u0) (Lowered.mach.mem u0) ρ.w := by
    rw [sT_W Person.LevelDec.decV_sound hP0, regs_of_rep hrep _ SL.N hNk]; rfl
  rw [NL_eq] at e
  obtain ⟨-, -, -, -, h4, h5, h6, -, -⟩ := headL hP0
  obtain ⟨l3, l4, l30⟩ := headL1 hP0
  rw [← hN, ← e]
  simp only [Tm.W_rop, Tm.W_var, evalR, BitVec.toNat_mul]
  have hb := NestArith.hwod (H := ((startEnv (M := Lowered.mach) ρ u0 u0).w 3).toNat)
    (W := ((startEnv (M := Lowered.mach) ρ u0 u0).w 4).toNat)
    (OD := ((startEnv (M := Lowered.mach) ρ u0 u0).w 30).toNat) h4 h5 h6
  have p1 := Nat.mul_le_mul l3 l4
  have p2 := Nat.mul_le_mul p1 l30
  generalize ((startEnv (M := Lowered.mach) ρ u0 u0).w 3).toNat = a at *
  generalize ((startEnv (M := Lowered.mach) ρ u0 u0).w 4).toNat = b at *
  generalize ((startEnv (M := Lowered.mach) ρ u0 u0).w 30).toNat = c at *
  have q1 : a * b < 2 ^ 64 := by have := Nat.mul_le_mul h4 h5; omega
  rw [Nat.mod_eq_of_lt q1, Nat.mod_eq_of_lt (by omega)]
  omega

end Person.ConvNest
