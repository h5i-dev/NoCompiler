import PersonScan.DisjointNestRule
import Person.Fast.RightRepackEntry
open NoCompiler.ISA.RV64

namespace Person.Program.Linux

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)

private abbrev M := PairCellReorder.mach
private abbrev R := rightNestSpec

/-- The checked final-pair edge reaches the reorder exit cut, carrying the
actual stack pointer and the run's remaining suffix. -/
theorem right_visit_exit_edge {w : Nat → Word} {s : State}
    (pc : s.pc = 0x10e3b4) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) (depth : (0#64).slt (s.reg 26) = true)
    (stack : s.reg 2 = w 2)
    (last : RightCellReplay.NextPair.pairRemains s = false) :
    RightCellReplay.Prefix s (fun u => R.Exit M NoCompiler.ISA.RV64.Rel.Lowered.isa w u ∧
      ∀ x, ¬ R.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w x → u.mem x = s.mem x) := by
  intro n finish run
  obtain ⟨u, m, ⟨atExit, active, sp, frame⟩, took, less, tail⟩ :=
    RightCellReplay.NextPair.repack_or_exit pc live ra depth run
  rw [last] at atExit
  change u.pc = 0x10e518 at atExit
  have exit : R.Exit M NoCompiler.ISA.RV64.Rel.Lowered.isa w u := by
    refine ⟨atExit, active, ?_⟩
    intro C identified
    obtain rfl : (R.exitC.getD default) = C := by rw [identified]; rfl
    let ρ : Env := ⟨w, fun _ _ => 0, fun _ => u.mem, M.uf⟩
    refine ⟨ρ, ?_, rfl, fun _ _ => rfl, ?_⟩
    · refine ⟨atExit, atExit, active, active, trivial, trivial, ?_, ?_, rfl, rfl, ?_⟩
      · intro q hq
        change q ∈ [(2, Tm.var 2)] at hq
        cases List.mem_singleton.mp hq
        exact sp.trans stack
      · intro q hq
        change q ∈ [(2, Tm.var 2)] at hq
        cases List.mem_singleton.mp hq
        exact sp.trans stack
      · intro q hq
        change q ∈ ([] : List Tm) at hq
        cases hq
    · intro b hb
      change b ∈ ([] : List BufInv) at hb
      cases hb
  refine ⟨u, m, ⟨exit, ?_⟩, took, less, tail⟩
  intro x outside
  apply frame x
  intro inside
  apply outside
  change (zoneR (w 2) 0 2184).mem x
  rw [← stack]
  change (x - (s.reg 2 - (0 : Word))).toNat < 2184
  change (x - (s.reg 2 - (0 : Word))).toNat < 136 at inside
  omega

/-- At the pair boundary the signed assembly guard is exactly the
comparison between the advanced rank and the total rank. -/
theorem right_pair_remaining_of_rank {ρ : Env} {s : State} {k N : Nat}
    (countdown : s.reg 20 = 0#64)
    (rank : (R.rank.eval (Rel.regN s) s.mem ρ.w).toNat = k + 1)
    (total : (R.N.eval (Rel.regN s) s.mem ρ.w).toNat = N)
    (pairSlot : loadVal .ld s.mem (s.reg 2 + 88#64) = 2#64 * ρ.w 39)
    (channelSlot : loadVal .ld s.mem (s.reg 2 + 128#64) = ρ.w 30)
    (pair : (ρ.w 39).toNat < 128) (channels : (ρ.w 30).toNat ≤ 256)
    (pixels : 0 < (ρ.w 41).toNat) (pixelBound : (ρ.w 41).toNat ≤ 16384)
    (even : (1#64 &&& ρ.w 30) = 0) :
    RightCellReplay.NextPair.pairRemains s = decide (k + 1 < N) := by
  have even' : ρ.w 30 &&& 1#64 = 0#64 := (BitVec.and_comm _ _).trans even
  obtain ⟨halfBound, half⟩ := Person.NestArith.srlw_half (ρ.w 30) channels even'
  let p := (ρ.w 39).toNat
  let d := (ρ.w 30).toNat
  let z := (ρ.w 41).toNat
  let h := (evalRW .srlw (ρ.w 30) 1#64).toNat
  have hp : p < 128 := pair
  have hh : h ≤ 128 := by omega
  have hz : z ≤ 16384 := pixelBound
  have twice : 2 * h = d := by omega
  have prod := Nat.mul_le_mul (Nat.le_of_lt hp) hz
  have prod' := Nat.mul_le_mul hh hz
  change (ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * s.reg 20).toNat = k + 1 at rank
  rw [countdown, BitVec.mul_zero, BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_mul] at rank
  change (p * z % 2^64 + z) % 2^64 = k + 1 at rank
  rw [Nat.mod_eq_of_lt (by omega : p * z < 2^64), Nat.mod_eq_of_lt (by omega)] at rank
  change (evalRW .srlw (loadVal .ld s.mem (s.reg 2 + 128#64)) 1#64 * ρ.w 41).toNat = N at total
  rw [channelSlot, BitVec.toNat_mul] at total
  change h * z % 2^64 = N at total
  rw [Nat.mod_eq_of_lt (by omega : h * z < 2^64)] at total
  unfold RightCellReplay.NextPair.pairRemains
  rw [pairSlot, channelSlot]
  let lhs := 2#64 * ρ.w 39 + 2#64
  have lhsNat : lhs.toNat = 2 * p + 2 := by
    unfold lhs
    rw [BitVec.toNat_add, BitVec.toNat_mul]
    change ((2 * p) % 2^64 + 2) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega : 2 * p < 2^64), Nat.mod_eq_of_lt (by omega)]
  change decide (lhs.toInt < (ρ.w 30).toInt) = _
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [lhsNat]; omega),
    BitVec.toInt_eq_toNat_of_lt (by omega : 2 * (ρ.w 30).toNat < 2^64), lhsNat,
    ← rank, ← total, ← Nat.add_one_mul]
  congr 1
  apply propext
  change ((2 * p + 2 : Nat) : Int) < (d : Int) ↔ (p + 1) * z < h * z
  constructor
  · intro lt
    exact Nat.mul_lt_mul_of_pos_right (by omega : p + 1 < h) pixels
  · intro lt
    have smaller : p + 1 < h := Nat.lt_of_mul_lt_mul_right lt
    omega

/-- Read the pair guard from the actual state after the pair stores. The
saved words are recovered from the disjoint write frame. -/
theorem right_pair_guard_from_cut {ρ : Env} {N k : Nat} {s u : State}
    (atCut : RightCutAt ρ N k s)
    (visit : RightCellReplay.PairFinished s u)
    (regs : RightCellReplay.Advance.Registers s u)
    (countdown : u.reg 20 = 0#64)
    (cells : 2384 ≤ (Person.ConvNest.c0R.W ρ - ρ.w 2).toNat ∧
      2384 ≤ (Person.ConvNest.c1R.W ρ - ρ.w 2).toNat) :
    RightCellReplay.NextPair.pairRemains u = decide (k + 1 < N) := by
  have cut := atCut.cut
  have oldRegs := cut.2.2.2.2.2.2.1
  have oldMem : s.mem = R.C.memL.M ρ := cut.2.2.2.2.2.2.2.2.1
  have facts := cut.2.2.2.2.2.2.2.2.2.2
  have sp : s.reg 2 = ρ.w 2 := oldRegs (2, .var 2) (by decide +kernel)
  have newSP : u.reg 2 = ρ.w 2 := (regs.1 2 (by decide)).trans sp
  have odd : s.reg 23 = Person.ConvNest.c1R.W ρ := oldRegs (23, Person.ConvNest.c1R) (by decide +kernel)
  have even : s.reg 23 - 1#64 = Person.ConvNest.c0R.W ρ := by
    rw [odd]
    simp only [Person.ConvNest.c0R, Person.ConvNest.c1R, Tm.W_rop, Tm.W_lit, evalR]
    bv_omega
  let next := {ρ with m := fun _ => u.mem}
  have mem : R.C.memL.M next = u.mem := right_visit_cut_memory oldMem even odd cells visit
  let pairT : Tm := .ld .ld R.C.memL (.rop .add (.var 2) (.lit 88))
  let channelT : Tm := .ld .ld R.C.memL (.rop .add (.var 2) (.lit 128))
  have pairNorm : norm pairT = .rop .mul (.lit 2) (.var 39) := by decide +kernel
  have channelNorm : norm channelT = .var 30 := by decide +kernel
  have savedPair : loadVal .ld u.mem (u.reg 2 + 88#64) = 2#64 * ρ.w 39 := by
    rw [newSP, ← mem]
    change pairT.W next = _
    rw [← norm_W next pairT, pairNorm]
    rfl
  have savedChannel : loadVal .ld u.mem (u.reg 2 + 128#64) = ρ.w 30 := by
    rw [newSP, ← mem]
    change channelT.W next = _
    rw [← norm_W next channelT, channelNorm]
    rfl
  have savedOld : loadVal .ld s.mem (s.reg 2 + 128#64) = ρ.w 30 := by
    rw [sp, oldMem]
    change channelT.W ρ = _
    rw [← norm_W ρ channelT, channelNorm]
    rfl
  have count := atCut.count
  change (evalRW .srlw (loadVal .ld s.mem (s.reg 2 + 128#64)) 1#64 * ρ.w 41).toNat = N at count
  have total : (R.N.eval (Rel.regN u) u.mem ρ.w).toNat = N := by
    change (evalRW .srlw (loadVal .ld u.mem (u.reg 2 + 128#64)) 1#64 * ρ.w 41).toNat = N
    rw [savedChannel]
    simpa only [savedOld] using count
  have pair := facts (.br .bltu (.var 39) (.lit 128)) (by decide +kernel)
  have ch := facts (.bnot (.br .bltu (.lit 256) (.var 30))) (by decide +kernel)
  have pixel := facts (.br .bltu (.var 40) (.var 41)) (by decide +kernel)
  have dims := facts (.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))) (by decide +kernel)
  have h := facts (.bnot (.br .bltu (.lit 128) (.var 3))) (by decide +kernel)
  have w := facts (.bnot (.br .bltu (.lit 128) (.var 4))) (by decide +kernel)
  have evenChan := facts (.br .beq (.rop .and (.var 30) (.lit 1)) (.lit 0)) (by decide +kernel)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, Tm.W_rop, evalBr, evalR, BitVec.ult,
    Bool.not_eq_true', beq_iff_eq] at pair ch pixel dims h w evenChan
  have area := Nat.mul_le_mul (Nat.le_of_not_gt (of_decide_eq_false h))
    (Nat.le_of_not_gt (of_decide_eq_false w))
  have pixels : (ρ.w 41).toNat ≤ 16384 := by
    rw [dims, BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt area (by decide))]
    exact area
  exact right_pair_remaining_of_rank countdown (right_same_pair_rank_at cut atCut.rank visit)
    total savedPair savedChannel (of_decide_eq_true pair)
    (Nat.le_of_not_gt (of_decide_eq_false ch))
    (Nat.zero_lt_of_lt (of_decide_eq_true pixel)) pixels
    ((BitVec.and_comm _ _).trans evenChan)

end Person.Program.Linux
