import PersonScan.RightNestCell
open NoCompiler.ISA.RV64

/-! The actual pixel countdown advances the reorder rank exactly once
within the current channel pair. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast

theorem right_same_pair_rank_at {ρ : Env} {k : Nat} {s u : State}
    (cut : Gen.CutHolds (M := PairCellReorder.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra
      rightNestSpec.C ρ (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) s s)
    (rank : (rightNestSpec.rank.eval (Rel.regN s) s.mem ρ.w).toNat = k)
    (visit : RightCellReplay.PairFinished s u) :
    (rightNestSpec.rank.eval (Rel.regN u) u.mem ρ.w).toNat = k + 1 := by
  have facts := cut.2.2.2.2.2.2.2.2.2.2
  have pixel := facts (.br .bltu (.var 40) (.var 41)) (by decide +kernel)
  have pair := facts (.br .bltu (.var 39) (.lit 128)) (by decide +kernel)
  have dims := facts (.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))) (by decide +kernel)
  have height := facts (.bnot (.br .bltu (.lit 128) (.var 3))) (by decide +kernel)
  have width := facts (.bnot (.br .bltu (.lit 128) (.var 4))) (by decide +kernel)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, Tm.W_rop, evalBr, evalR, BitVec.ult,
    Bool.not_eq_true', beq_iff_eq] at pixel pair dims height width
  have pixelBound : (ρ.w 40).toNat < (ρ.w 41).toNat := of_decide_eq_true pixel
  have pairBound : (ρ.w 39).toNat < 128 := of_decide_eq_true pair
  have hBound : (ρ.w 3).toNat ≤ 128 := Nat.le_of_not_gt (of_decide_eq_false height)
  have wBound : (ρ.w 4).toNat ≤ 128 := Nat.le_of_not_gt (of_decide_eq_false width)
  have areaBound := Nat.mul_le_mul hBound wBound
  have pixels : (ρ.w 41).toNat ≤ 16384 := by
    rw [dims, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    exact areaBound
  have maxRank := Nat.mul_le_mul (Nat.le_of_lt pairBound) pixels
  have count : s.reg 20 = ρ.w 41 - ρ.w 40 :=
    cut.2.2.2.2.2.2.1 (20, .rop .sub (.var 41) (.var 40)) (by decide +kernel)
  have rawRank : ρ.w 39 * ρ.w 41 + ρ.w 40 =
      ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * s.reg 20 := by
    rw [count]
    generalize ρ.w 39 * ρ.w 41 = q
    bv_omega
  change (ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * s.reg 20).toNat = k at rank
  rw [← rawRank] at rank
  have less : (ρ.w 39 * ρ.w 41 + ρ.w 40).toNat + 1 < 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul,
      Nat.mod_eq_of_lt (by omega : (ρ.w 39).toNat * (ρ.w 41).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  change (ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * u.reg 20).toNat = k + 1
  rw [visit.1.2]
  have advanced : ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * (s.reg 20 - 1#64) =
      (ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * s.reg 20) + 1#64 := by
    generalize ρ.w 39 * ρ.w 41 = q
    bv_omega
  rw [advanced, ← rawRank, BitVec.toNat_add]
  change ((ρ.w 39 * ρ.w 41 + ρ.w 40).toNat + 1) % 2 ^ 64 = k + 1
  rw [Nat.mod_eq_of_lt less, rank]

theorem right_same_pair_rank {w : Nat → Word} {N k : Nat} {s u : State}
    (inv : rightNestSpec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N k s)
    (visit : RightCellReplay.PairFinished s u) :
    ∃ ρ : Env, (∀ j, j < 32 → ρ.w j = w j) ∧
      (rightNestSpec.rank.eval (Rel.regN u) u.mem ρ.w).toNat = k + 1 := by
  obtain ⟨ρ, cut, _, _, shared, rank, _, _⟩ := inv
  exact ⟨ρ, shared, right_same_pair_rank_at cut rank visit⟩

end Person.Program.Linux
