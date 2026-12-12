import PersonScan.RightVisitExit
import PersonScan.RightVisitProgress
open NoCompiler.ISA.RV64

namespace Person.Program.Linux

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)

private abbrev M := PairCellReorder.mach
private abbrev R := rightNestSpec

private theorem right_pair_depth {ρ : Env} {N k : Nat} {s u : State}
    (atCut : RightCutAt ρ N k s) (regs : RightCellReplay.Advance.Registers s u) :
    (0#64).slt (u.reg 26) = true := by
  have depth : s.reg 26 = ρ.w 31 :=
    atCut.cut.2.2.2.2.2.2.1 (26, .var 31) (by decide +kernel)
  have kept : u.reg 26 = s.reg 26 := regs.1 26 (by decide)
  rw [kept, depth]
  have facts := atCut.cut.2.2.2.2.2.2.2.2.2.2
  have positive := facts (.bnot (.br .bltu (.var 42) (.lit 1))) (by decide +kernel)
  have bounded := facts (.bnot (.br .bltu (.lit 32) (.var 42))) (by decide +kernel)
  have size := facts (.br .beq (.var 31) (.rop .mul (.lit 8) (.var 42))) (by decide +kernel)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, Tm.W_rop, evalBr, evalR, BitVec.ult,
    Bool.not_eq_true', beq_iff_eq] at positive bounded size
  have p : 1 ≤ (ρ.w 42).toNat := Nat.le_of_not_gt (of_decide_eq_false positive)
  have b : (ρ.w 42).toNat ≤ 32 := Nat.le_of_not_gt (of_decide_eq_false bounded)
  have sized : (ρ.w 31).toNat = 8 * (ρ.w 42).toNat := by
    rw [size, BitVec.toNat_mul]
    change (8 * (ρ.w 42).toNat) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  change decide ((0 : Int) < (ρ.w 31).toInt) = true
  rw [BitVec.toInt_eq_toNat_of_lt (by omega : 2 * (ρ.w 31).toNat < 2 ^ 64)]
  exact decide_eq_true (by omega)

/-- At the exhausted pixel of the final pair, append the checked exit
edge to the cell segment, preserving its output footprint. -/
theorem right_finish_last_visit {ρ : Env} {w : Nat → Word} {N k n : Nat}
    {s u finish : State}
    (atCut : RightCutAt ρ N k s) (shared : ∀ j, j < 32 → ρ.w j = w j)
    (pair : RightCellReplay.PairFinished s u) (regs : RightCellReplay.Advance.Registers s u)
    (cellSteps : Core.Steps (M.step cRcF) (M.inD Drc) s u)
    (tail : Core.Run.N (M.step cRcF) (M.inD Drc) n u finish)
    (pc : u.pc = 0x10e3b4) (zero : u.reg 20 = 0#64) (lastRank : k + 1 = N)
    (cells : 2384 ≤ (Person.ConvNest.c0R.W ρ - ρ.w 2).toNat ∧
      2384 ≤ (Person.ConvNest.c1R.W ρ - ρ.w 2).toNat) :
    ∃ v m, m < n ∧ Core.Run.N (M.step cRcF) (M.inD Drc) m v finish ∧
      (R.toSideAt M NoCompiler.ISA.RV64.Rel.Lowered.isa cRcF Drc w N
        (fun s v => ∃ u, RightCellReplay.PairFinished s u ∧
          ∀ x, ¬ R.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w x → v.mem x = u.mem x)).Seg k s v ∧
      R.Exit M NoCompiler.ISA.RV64.Rel.Lowered.isa w v := by
  have remaining := right_pair_guard_from_cut atCut pair regs zero cells
  rw [lastRank] at remaining
  have last : RightCellReplay.NextPair.pairRemains u = false :=
    remaining.trans (decide_eq_false (Nat.lt_irrefl _))
  have oldSP : s.reg 2 = ρ.w 2 := atCut.cut.2.2.2.2.2.2.1 (2, .var 2) (by decide +kernel)
  have sp : u.reg 2 = w 2 := (regs.1 2 (by decide)).trans (oldSP.trans (shared 2 (by decide)))
  obtain ⟨v, m, ⟨exit, frame⟩, edge, less, rest⟩ :=
    right_visit_exit_edge pc regs.2.2.2.1 regs.2.2.2.2 (right_pair_depth atCut regs) sp last tail
  have original := right_pair_segment (w := w) (N := N) (k := k) cellSteps pair
  refine ⟨v, m, less, rest, ⟨cellSteps.trans edge, ?_, u, pair, frame⟩, exit⟩
  intro x out scratch
  exact (frame x scratch).trans (original.2.1 x out scratch)


end Person.Program.Linux
