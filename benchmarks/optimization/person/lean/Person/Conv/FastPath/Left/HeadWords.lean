import Person.Conv.FastPath.Left.VisitTable

/-! L's head facts as words (the ones the out byte's value reads). -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

theorem le_of_fact {ρ : Env} {a b : Tm} (h : (Tm.bnot (.br .bltu b a)).B ρ = true) : a.W ρ ≤ b.W ρ := by
  simp only [Tm.B_bnot, Tm.B_br, evalBr, Bool.not_eq_true', BitVec.ult] at h
  exact BitVec.le_def.2 (by simpa [decide_eq_false_iff_not, Nat.not_lt] using h)

theorem lt_of_fact {ρ : Env} {a b : Tm} (h : (Tm.br .bltu a b).B ρ = true) : a.W ρ < b.W ρ := by
  simp only [Tm.B_br, evalBr, BitVec.ult] at h
  exact BitVec.lt_def.2 (by simpa using h)

theorem eq_of_fact {ρ : Env} {a b : Tm} (h : (Tm.br .beq a b).B ρ = true) : a.W ρ = b.W ρ := by
  simp only [Tm.B_br, evalBr] at h
  simpa using h

structure HeadW (ρ : Env) : Prop where
  b0 : ρ.w 32 = 0
  y : ρ.w 33 < ρ.w 3
  x : ρ.w 34 < ρ.w 4
  oc : ρ.w 35 < ρ.w 30
  H : ρ.w 3 ≤ 128#64
  W : ρ.w 4 ≤ 128#64
  OD : ρ.w 30 ≤ 256#64
  D8 : 8#64 ≤ ρ.w 31
  D : ρ.w 31 ≤ 256#64
  D7 : ρ.w 31 &&& 7#64 = 0#64
  Osp : ρ.w 29 + ρ.w 3 * ρ.w 4 * ρ.w 30 ≤ ρ.w 2
  sp : ρ.w 2 < 0x1000000000000000#64
  IN2 : ρ.w 14 + ρ.w 3 * ρ.w 4 * ρ.w 31 ≤ ρ.w 29
  FL2 : ρ.w 16 + ρ.w 30 * ρ.w 31 ≤ ρ.w 29
  MU2 : ρ.w 11 + 4#64 * ρ.w 30 ≤ ρ.w 29
  SH2 : ρ.w 12 + 4#64 * ρ.w 30 ≤ ρ.w 29
  BI2 : ρ.w 17 + 4#64 * ρ.w 30 ≤ ρ.w 29
  O1 : ρ.w 29 ≤ ρ.w 29 + ρ.w 3 * ρ.w 4 * ρ.w 30
  IN1 : ρ.w 14 ≤ ρ.w 14 + ρ.w 3 * ρ.w 4 * ρ.w 31
  FL1 : ρ.w 16 ≤ ρ.w 16 + ρ.w 30 * ρ.w 31
  MU1 : ρ.w 11 ≤ ρ.w 11 + 4#64 * ρ.w 30
  SH1 : ρ.w 12 ≤ ρ.w 12 + 4#64 * ρ.w 30
  BI1 : ρ.w 17 ≤ ρ.w 17 + 4#64 * ρ.w 30

theorem headW {ρ : Env} (hP : P0L.Holds ρ) : HeadW ρ := by
  have g := fun f (hf : f ∈ SL.C.facts) => fact_of hP hf
  exact {
    b0 := eq_of_fact (g _ (memL (.br .beq (.var 32) (.lit 0x0#64))))
    y := lt_of_fact (g _ (memL (.br .bltu (.var 33) (.var 3))))
    x := lt_of_fact (g _ (memL (.br .bltu (.var 34) (.var 4))))
    oc := lt_of_fact (g _ (memL (.br .bltu (.var 35) (.var 30))))
    H := le_of_fact (g _ (memL (.bnot (.br .bltu (.lit 0x80#64) (.var 3)))))
    W := le_of_fact (g _ (memL (.bnot (.br .bltu (.lit 0x80#64) (.var 4)))))
    OD := le_of_fact (g _ (memL (.bnot (.br .bltu (.lit 0x100#64) (.var 30)))))
    D8 := le_of_fact (g _ (memL (.bnot (.br .bltu (.var 31) (.lit 0x8#64)))))
    D := le_of_fact (g _ (memL (.bnot (.br .bltu (.lit 0x100#64) (.var 31)))))
    D7 := eq_of_fact (g _ (memL (.br .beq (.rop .and (.var 31) (.lit 0x7#64)) (.lit 0x0#64))))
    Osp := le_of_fact (g _ (memL (.bnot (.br .bltu (.var 2) (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30)))))))
    sp := lt_of_fact (g _ (memL (.br .bltu (.var 2) (.lit 0x1000000000000000#64))))
    IN2 := le_of_fact (g _ (memL (.bnot (.br .bltu (.var 29) (.rop .add (.var 14) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 31)))))))
    FL2 := le_of_fact (g _ (memL (.bnot (.br .bltu (.var 29) (.rop .add (.var 16) (.rop .mul (.var 30) (.var 31)))))))
    MU2 := le_of_fact (g _ (memL (.bnot (.br .bltu (.var 29) (.rop .add (.var 11) (.rop .mul (.lit 0x4#64) (.var 30)))))))
    SH2 := le_of_fact (g _ (memL (.bnot (.br .bltu (.var 29) (.rop .add (.var 12) (.rop .mul (.lit 0x4#64) (.var 30)))))))
    BI2 := le_of_fact (g _ (memL (.bnot (.br .bltu (.var 29) (.rop .add (.var 17) (.rop .mul (.lit 0x4#64) (.var 30)))))))
    O1 := le_of_fact (g _ (memL (.bnot (.br .bltu (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))) (.var 29)))))
    IN1 := le_of_fact (g _ (memL (.bnot (.br .bltu (.rop .add (.var 14) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 31))) (.var 14)))))
    FL1 := le_of_fact (g _ (memL (.bnot (.br .bltu (.rop .add (.var 16) (.rop .mul (.var 30) (.var 31))) (.var 16)))))
    MU1 := le_of_fact (g _ (memL (.bnot (.br .bltu (.rop .add (.var 11) (.rop .mul (.lit 0x4#64) (.var 30))) (.var 11)))))
    SH1 := le_of_fact (g _ (memL (.bnot (.br .bltu (.rop .add (.var 12) (.rop .mul (.lit 0x4#64) (.var 30))) (.var 12)))))
    BI1 := le_of_fact (g _ (memL (.bnot (.br .bltu (.rop .add (.var 17) (.rop .mul (.lit 0x4#64) (.var 30))) (.var 17))))) }

end Person.ConvNest
