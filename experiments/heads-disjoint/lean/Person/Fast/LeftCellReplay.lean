import Person.Conv.FastPath.Prelude.ReplayMatches
import Person.Conv.FastPath.Prelude.ReplayEndpoints
import Person.Fast.DisjointLeftVisit
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
/-! Rust-generated replay of the original ELF from the output-cell head
to the dot loop. The checker keeps both skip edges, and the coordinate
bounds rule them out in the concrete entry state. -/
namespace Person.Fast.LeftCellReplay
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Conv.FinalImage (cLc)
open Person.ConvHot (Drc)
open NoCompiler.Rel.Reorder (zoneR inZoneH inZoneH_sound)

def code : Code := ⟨0x8d69c, #[0x00000593#32, 0x00000613#32, 0x00000513#32, 0x04813683#32, 0x0c913023#32, 0x02d4c6bb#32, 0x036688bb#32, 0x06813703#32, 0x00872303#32, 0x00c7a803#32, 0x0107a683#32, 0x0087a283#32, 0x00c72783#32, 0x0ef13423#32, 0x01072783#32, 0x02d80833#32, 0x0dc13423#32, 0x03c282bb#32, 0x025802b3#32, 0x06013703#32, 0x00570933#32, 0x05813703#32, 0x011702b3#32, 0x0263833b#32, 0x02fd83bb#32, 0x0180006f#32, 0x00158593#32, 0x0016061b#32, 0x01090933#32, 0x0f013703#32, 0xeee580e3#32, 0x037608bb#32, 0x008888bb#32, 0x0008ae13#32, 0x0188aeb3#32, 0x001ece93#32, 0x01ceee33#32, 0xfc0e1ae3#32, 0x00000e93#32, 0x011308bb#32, 0x0e813703#32, 0x031708bb#32, 0x0e013703#32, 0x011708bb#32, 0x03178f3b#32, 0x00090893#32, 0x0180006f#32, 0x001e0e13#32, 0x001e8e9b#32, 0x00d888b3#32, 0x007f0f3b#32, 0xf93e0ee3#32, 0x03be8fbb#32, 0x014f8fbb#32, 0x000faa93#32, 0x001aca93#32, 0x019fafb3#32, 0x01faffb3#32, 0xfc0f8ae3#32, 0x01e280b3#32, 0x000b0a93#32, 0x00088f93#32]⟩
def cuts : List (Word × Nat) := [(0x8d704, 1), (0x8d758, 1), (0x8d794, 1)]
def entry : Word := 0x8d69c
def fuel : Nat := 90
def tree : Gen.Replay :=
  (.next 0x8d69c 0x00000593 (.next 0x8d6a0 0x00000613 (.next 0x8d6a4 0x00000513 (.next 0x8d6a8 0x04813683 (.next 0x8d6ac 0x0c913023 (.next 0x8d6b0 0x02d4c6bb (.next 0x8d6b4 0x036688bb (.next 0x8d6b8 0x06813703 (.next 0x8d6bc 0x00872303 (.next 0x8d6c0 0x00c7a803 (.next 0x8d6c4 0x0107a683 (.next 0x8d6c8 0x0087a283 (.next 0x8d6cc 0x00c72783 (.next 0x8d6d0 0x0ef13423 (.next 0x8d6d4 0x01072783 (.next 0x8d6d8 0x02d80833 (.next 0x8d6dc 0x0dc13423 (.next 0x8d6e0 0x03c282bb (.next 0x8d6e4 0x025802b3 (.next 0x8d6e8 0x06013703 (.next 0x8d6ec 0x00570933 (.next 0x8d6f0 0x05813703 (.next 0x8d6f4 0x011702b3 (.next 0x8d6f8 0x0263833b (.next 0x8d6fc 0x02fd83bb (.next 0x8d700 0x0180006f (.next 0x8d718 0x037608bb (.next 0x8d71c 0x008888bb (.next 0x8d720 0x0008ae13 (.next 0x8d724 0x0188aeb3 (.next 0x8d728 0x001ece93 (.next 0x8d72c 0x01ceee33 (.fork 0x8d730 0xfc0e1ae3 (.stop (some 0x8d704)) (.next 0x8d734 0x00000e93 (.next 0x8d738 0x011308bb (.next 0x8d73c 0x0e813703 (.next 0x8d740 0x031708bb (.next 0x8d744 0x0e013703 (.next 0x8d748 0x011708bb (.next 0x8d74c 0x03178f3b (.next 0x8d750 0x00090893 (.next 0x8d754 0x0180006f (.next 0x8d76c 0x03be8fbb (.next 0x8d770 0x014f8fbb (.next 0x8d774 0x000faa93 (.next 0x8d778 0x001aca93 (.next 0x8d77c 0x019fafb3 (.next 0x8d780 0x01faffb3 (.fork 0x8d784 0xfc0f8ae3 (.stop (some 0x8d758)) (.next 0x8d788 0x01e280b3 (.next 0x8d78c 0x000b0a93 (.next 0x8d790 0x00088f93 (.stop (some 0x8d794))))))))))))))))))))))))))))))))))))))))))))))))))))))
def seed : Path := factsPath []
def outcomes :=
  (Person.Fast.PersonFullUse.play code Person.ConvHot.Drc cuts fuel entry seed tree).getD []


def rowWord : Tm := .rwop .addw (.var 8) (.lit 0)
def colWord : Tm := .rwop .addw (.var 20) (.lit 0)

def badRow : Tm :=
  .br .beq (.rop .or (.b2w (.br .blt rowWord (.lit 0)))
    (.b2w (.bnot (.br .blt rowWord (.var 24))))) (.lit 0)

def badCol : Tm :=
  .br .beq (.rop .and (.b2w (.br .blt colWord (.var 25)))
    (.b2w (.bnot (.br .blt colWord (.lit 0))))) (.lit 0)

theorem branchesChecked : outcomes.all (fun o =>
    o.1.pc == some 0x8d794 ||
    o.2.contains (badRow, false) || o.2.contains (badCol, true)) = true := by decide +kernel


private theorem signed_bounds {x limit : Word}
    (lt : x.toNat < limit.toNat) (small : limit.toNat ≤ 128) :
    (evalRW .addw x 0#64).slt limit = true ∧
      (evalRW .addw x 0#64).slt 0#64 = false := by
  have add : evalRW .addw x 0#64 = x := by
    rw [NLemma.addw_exact]
    · exact BitVec.add_zero _
    · change x.toNat + 0 < 2 ^ 31
      omega
  rw [add]
  simp only [BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not]
  rw [BitVec.toInt_eq_toNat_of_lt (by omega : 2 * x.toNat < 2 ^ 64),
    BitVec.toInt_eq_toNat_of_lt (by omega : 2 * limit.toNat < 2 ^ 64)]
  change (x.toNat : Int) < (limit.toNat : Int) ∧ ¬ (x.toNat : Int) < 0
  omega

theorem successfulBranch {ρ : Env} {o : Side × Path} (mem : o ∈ outcomes)
    (holds : o.2.Holds ρ)
    (y : (ρ.w 8).toNat < (ρ.w 24).toNat) (height : (ρ.w 24).toNat ≤ 128)
    (x : (ρ.w 20).toNat < (ρ.w 25).toNat) (width : (ρ.w 25).toNat ≤ 128) :
    o.1.pc = some 0x8d794 := by
  have row := signed_bounds y height
  have col := signed_bounds x width
  have rowTaken : badRow.B ρ = true := by
    simp [badRow, rowWord, Tm.B, Tm.eval, evalBr, evalR, bool64, row.1, row.2]
  have colTaken : badCol.B ρ = false := by
    simp [badCol, colWord, Tm.B, Tm.eval, evalBr, evalR, bool64, col.1, col.2]
  have ends := List.all_eq_true.mp branchesChecked o mem
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at ends
  rcases ends with (ok | row) | col
  · exact ok
  · have h := holds _ row
    simp [rowTaken] at h
  · have h := holds _ col
    simp [colTaken] at h



theorem accepted : (Person.Fast.PersonFullUse.play code Drc cuts fuel entry seed tree).isSome = true := by decide +kernel

theorem linked : ∀ pc w, code.fetch pc = some w → cLc.fetch pc = some w :=
  Person.Fast.PersonFinalMatches.matched (by decide +kernel)


private theorem stackChecked : outcomes.all (fun o => (base o.1.mem == .mvar 0) &&
    (stores o.1.mem).all (fun p => inZoneH NoCompiler.ISA.RV64.Rel.Lowered.isa 0 352 p.1 p.2)) = true := by decide +kernel

private theorem accumulatorChecked : outcomes.all (fun o =>
    o.1.pc != some 0x8d794 ||
      ((get o.1 10 == .lit 0) && (get o.1 21 == get o.1 22) && (get o.1 22 == .var 22) && (get o.1 26 == .var 26))) = true := by decide +kernel

def DotStart (s u : State) : Prop :=
  (u.pc = 0x8d794 ∧ u.exit = none) ∧
  (u.reg 10 = 0#64 ∧ u.reg 21 = u.reg 22 ∧ u.reg 22 = s.reg 22 ∧ u.reg 26 = s.reg 26) ∧
  ∀ a, ¬ (zoneR (s.reg 2) 0 352).mem a → u.mem a = s.mem a

/-- Enter the first dot product from an in-range original output cell. -/
theorem dot_start {s finish : State} {n : Nat}
    (pc : s.pc = 0x8d69c) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (y : (s.reg 8).toNat < (s.reg 24).toNat) (height : (s.reg 24).toNat ≤ 128)
    (x : (s.reg 20).toNat < (s.reg 25).toNat) (width : (s.reg 25).toNat ≤ 128)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) n s finish) :
    ∃ u m, DotStart s u ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) m u finish ∧ m < n := by
  have rep := Gen.entrySide_rep (M := mach cLc) 1 s entry pc live trivial
  refine applyPlan (Post := DotStart s)
    linked (by exact accepted) rep link (by simp [seed, factsPath, Path.Holds]) run ?_
  intro o member guards u hu
  have endpoint := successfulBranch member guards y height x width
  have initial := List.all_eq_true.mp accumulatorChecked o member
  simp only [endpoint, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at initial
  have acc := hu.2.2.1 10 (by decide)
  rw [initial.1.1.1] at acc
  have remaining := hu.2.2.1 21 (by decide)
  rw [initial.1.1.2] at remaining
  have depth := hu.2.2.1 22 (by decide)
  rw [initial.1.2] at depth
  have scale := hu.2.2.1 26 (by decide)
  rw [initial.2] at scale
  refine ⟨⟨pc_of_output hu endpoint, hu.2.1⟩,
    ⟨acc, remaining.trans (hu.2.2.1 22 (by decide)).symm, depth, scale⟩, ?_⟩
  intro a exterior
  have frame := List.all_eq_true.mp stackChecked o member
  simp only [Bool.and_eq_true, beq_iff_eq] at frame
  have memory : u.mem = o.1.mem.M (Gen.entryEnv (M := mach cLc) s) := hu.2.2.2.2.1
  rw [memory, M_of_not_stores, frame.1]
  · rfl
  · intro p hp
    exact Nat.le_of_not_gt (fun hit =>
      exterior (inZoneH_sound NoCompiler.ISA.RV64.Rel.Lowered.isa (Gen.entryEnv (M := mach cLc) s)
        (List.all_eq_true.mp frame.2 p hp) hit))


open NoCompiler.Rel.Reorder in
/-- The recurring left cut supplies the bounds for both signed guard checks. -/
theorem dot_start_of_inv {s finish : State} {n N k : Nat} {w : Nat → Word}
    (inv : DisjointLeftVisit.spec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N k s)
    (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) n s finish) :
    ∃ u m, DotStart s u ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) m u finish ∧ m < n := by
  obtain ⟨ρ, cut, _⟩ := inv
  have yReg : s.reg 8 = ρ.w 33 := cut.2.2.2.2.2.2.1 (8, .var 33) (by decide +kernel)
  have hReg : s.reg 24 = ρ.w 3 := cut.2.2.2.2.2.2.1 (24, .var 3) (by decide +kernel)
  have xReg : s.reg 20 = ρ.w 34 := cut.2.2.2.2.2.2.1 (20, .var 34) (by decide +kernel)
  have wReg : s.reg 25 = ρ.w 4 := cut.2.2.2.2.2.2.1 (25, .var 4) (by decide +kernel)
  have facts := cut.2.2.2.2.2.2.2.2.2.2
  have y := facts (.br .bltu (.var 33) (.var 3)) (by decide +kernel)
  have x := facts (.br .bltu (.var 34) (.var 4)) (by decide +kernel)
  have h := facts (.bnot (.br .bltu (.lit 128) (.var 3))) (by decide +kernel)
  have b := facts (.bnot (.br .bltu (.lit 128) (.var 4))) (by decide +kernel)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, evalBr, BitVec.ult,
    Bool.not_eq_true'] at y x h b
  exact dot_start cut.1 cut.2.2.1 link (by rw [yReg, hReg]; exact of_decide_eq_true y)
    (by rw [hReg]; exact Nat.le_of_not_gt (of_decide_eq_false h))
    (by rw [xReg, wReg]; exact of_decide_eq_true x)
    (by rw [wReg]; exact Nat.le_of_not_gt (of_decide_eq_false b)) run

end Person.Fast.LeftCellReplay
