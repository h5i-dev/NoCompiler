import Person.Nest.TabROk
import Person.Nest.HNL

/-! `hNR`: R's nest has a visit (`0 < N`, `N = (OD/2)·P`). -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem SR_wf : SR.C.wf = true ∧ SR.C.retL = false ∧ SR.N.regsOk true = true := by native_decide

theorem hNR : ∀ w0 N u0, Person.ConvReorder.BCI.R.right.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 → 0 < N := by
  intro w0 N u0 h
  have h' : SR.Inv Lowered.mach Lowered.isa w0 N 0 u0 := h
  obtain ⟨hwf, hretL, hNk⟩ := SR_wf
  obtain ⟨ρ, hrep, hP0, -, -, -, hN⟩ := inv_start hwf hretL h'
  have e : (SR.sT Person.LevelDec.decV SR.N).W (startEnv (M := Lowered.mach) ρ u0 u0) =
      SR.N.eval (Lowered.mach.reg u0) (Lowered.mach.mem u0) ρ.w := by
    rw [sT_W Person.LevelDec.decV_sound hP0, regs_of_rep hrep _ SR.N hNk]; rfl
  rw [NR_eq] at e
  have hP : P0R.Holds (startEnv (M := Lowered.mach) ρ u0 u0) := hP0
  obtain ⟨-, -, -, he, h3, h4, h5, h6, -, -⟩ := headR hP
  have g := fun f (hf : f ∈ SR.C.facts) => fact_of hP hf
  have l3 := g _ (memR (.bnot (.br .bltu (.var 3) (.lit 0x1#64))))
  have l4 := g _ (memR (.bnot (.br .bltu (.var 4) (.lit 0x1#64))))
  have l30 := g _ (memR (.bnot (.br .bltu (.var 30) (.lit 0x2#64))))
  simp [Tm.B, Tm.eval, evalBr, BitVec.ult] at l3 l4 l30
  clear hP g hP0 hrep
  rw [← hN, ← e]
  simp only [Tm.W_rop, Tm.W_var, Tm.W_lit, Tm.W_rwop, evalR]
  have es := (NestArith.srlw_half _ h6 he).2
  rw [h3]
  generalize evalRW .srlw ((startEnv (M := Lowered.mach) ρ u0 u0).w 30) 1#64 = s at es ⊢
  have hHW : ((startEnv (M := Lowered.mach) ρ u0 u0).w 3 * (startEnv (M := Lowered.mach) ρ u0 u0).w 4).toNat =
      ((startEnv (M := Lowered.mach) ρ u0 u0).w 3).toNat * ((startEnv (M := Lowered.mach) ρ u0 u0).w 4).toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul h4 h5; omega)]
  generalize (startEnv (M := Lowered.mach) ρ u0 u0).w 3 * (startEnv (M := Lowered.mach) ρ u0 u0).w 4 = P at hHW ⊢
  have p1 := Nat.mul_le_mul (Nat.succ_le_of_lt (by omega : 0 < ((startEnv (M := Lowered.mach) ρ u0 u0).w 3).toNat))
    (Nat.succ_le_of_lt (by omega : 0 < ((startEnv (M := Lowered.mach) ρ u0 u0).w 4).toNat))
  have p2 := Nat.mul_le_mul h4 h5
  have hs1 : 1 ≤ s.toNat := by omega
  have hs2 : s.toNat ≤ 128 := by omega
  have := Nat.mul_le_mul hs2 (by omega : P.toNat ≤ 16384)
  have := Nat.mul_le_mul hs1 (by omega : 1 ≤ P.toNat)
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  omega

end Person.ConvNest
