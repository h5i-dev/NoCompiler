import PersonScan.DisjointRightVisits
import PersonScan.RightRepackPins
open NoCompiler.ISA.RV64

/-! The right side's repack step (`RightNextPairStep`) and the full `VisitsP` for the right
nest, from three entry-word facts (`RepackLayout`): the stack is low, and the filter array
misses the stack window and does not wrap. -/

namespace Person.Fast.RightCellReplay.NextPair
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open PersonFullUse PersonEndpointUse
open Person.Conv.FinalImage (cRcF)

private def loadSlotK (off : Word) : Tm :=
  .ld .ld (.mvar 0) (.rop .add (.var 2) (.lit off))

private def pairTestK : Tm :=
  .br .blt (.rop .add (loadSlotK 88) (.lit 2)) (loadSlotK 128)

private def depthTestK : Tm := .br .blt (.lit 0) (.var 26)

private def scratchStoreK (m : Tm) (offset : Word) : Tm :=
  .st 8 m (.rop .add (.var 2) (.lit offset))
    (.rop .add (loadSlotK offset) (.lit 2))

private def packMemK : Tm := scratchStoreK (scratchStoreK (.mvar 0) 80) 88

/-- The scalar arguments the pack edge leaves alone. -/
def packKept : List Nat := [9, 24, 25, 27]

private theorem packPinsK : outcomes.all (fun o =>
    ((o.1.pc == some 0x10e518) && o.2.contains (pairTestK, false)) ||
    ((o.1.pc == some 0x10e418) && o.2.contains (depthTestK, false)) ||
    ((o.1.pc == some 0x10e3f0) &&
      (get o.1 1 == .var 1) && (get o.1 2 == .var 2) &&
      (norm (get o.1 10) == norm (.rop .add (.var 2) (.lit 136))) &&
      (norm (get o.1 11) == norm (loadSlotK 24)) &&
      (norm (get o.1 12) == norm (.rop .add (loadSlotK 72) (loadSlotK 56))) &&
      (norm (get o.1 16) == norm (.rop .add (loadSlotK 72) (loadSlotK 56))) &&
      (get o.1 26 == .var 26) && (norm o.1.mem == norm packMemK) &&
      packKept.all (fun r => norm (get o.1 r) == norm (.var r)))) = true := by
  decide +kernel

private theorem pair_testK (s : State) :
    pairTestK.B (Gen.entryEnv (M := mach cRcF) s) = pairRemains s := by
  simp only [pairTestK, loadSlotK, Tm.B_br, Tm.W_ld, Tm.W_rop, Tm.W_var, Tm.W_lit,
    Tm.M_mvar, evalR, evalBr, pairRemains]
  rfl

private theorem depth_testK (s : State) :
    depthTestK.B (Gen.entryEnv (M := mach cRcF) s) = (0#64).slt (s.reg 26) := by
  simp only [depthTestK, Tm.B_br, Tm.W_var, Tm.W_lit, evalBr]
  rfl

/-- `pack_arguments`, also keeping the scalar arguments. -/
theorem pack_arguments_kept {s : State} (pc : s.pc = 0x10e3b4) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) (depth : (0#64).slt (s.reg 26) = true)
    (more : pairRemains s = true) :
    Prefix s (fun t => PackArguments s t ∧ ∀ r ∈ packKept, Rel.regN t r = Rel.regN s r) := by
  intro n finish run
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s entry pc live trivial
  obtain ⟨t, m, args, steps, tail, less⟩ :=
    applyPlan (Post := fun t => PackArguments s t ∧ ∀ r ∈ packKept, Rel.regN t r = Rel.regN s r)
      linked accepted rep ra
      (by simp [seed, factsPath, Path.Holds]) run (by
      intro o member path t ht
      have pins := List.all_eq_true.mp packPinsK o member
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at pins
      rcases pins with (⟨_, exhausted⟩ | ⟨_, noDepth⟩) | ⟨packed, kept⟩
      · have fact : pairTestK.B (Gen.entryEnv (M := mach cRcF) s) = false :=
          path (pairTestK, false) exhausted
        rw [pair_testK, more] at fact
        cases fact
      · have fact : depthTestK.B (Gen.entryEnv (M := mach cRcF) s) = false :=
          path (depthTestK, false) noDepth
        rw [depth_testK, depth] at fact
        cases fact
      · obtain ⟨⟨⟨⟨⟨⟨⟨⟨atPack, link⟩, stack⟩, buf⟩, count⟩, arg⟩, filter⟩, keptDepth⟩, mem⟩ := packed
        let ρ := Gen.entryEnv (M := mach cRcF) s
        have interpret (r : Nat) (hr : r < 32) {v : Tm}
            (eq : norm (get o.1 r) = norm v) : Rel.regN t r = v.W ρ := by
          have bound := ht.2.2.1 r hr
          change Rel.regN t r = (get o.1 r).W ρ at bound
          have terms := congrArg (Tm.W ρ) eq
          rw [norm_W, norm_W] at terms
          exact bound.trans terms
        have argV := interpret 12 (by decide) arg
        have filterV := interpret 16 (by decide) filter
        have memory : t.mem = o.1.mem.M ρ := ht.2.2.2.2.1
        have effect := congrArg (Tm.M ρ) mem
        rw [show (norm o.1.mem).M ρ = o.1.mem.M ρ from congrArg V.M (norm_eval ρ _),
          show (norm packMemK).M ρ = packMemK.M ρ from congrArg V.M (norm_eval ρ _)] at effect
        refine ⟨⟨pc_of_output ht atPack, ht.2.1,
          interpret 1 (by decide) (congrArg norm link),
          interpret 2 (by decide) (congrArg norm stack),
          interpret 10 (by decide) buf, interpret 11 (by decide) count,
          filterV, argV.trans filterV.symm,
          interpret 26 (by decide) (congrArg norm keptDepth), memory.trans effect⟩, ?_⟩
        intro r hr
        have pin := List.all_eq_true.mp kept r hr
        rw [beq_iff_eq] at pin
        simp only [packKept, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact interpret 9 (by decide) pin
        · exact interpret 24 (by decide) pin
        · exact interpret 25 (by decide) pin
        · exact interpret 27 (by decide) pin)
  exact ⟨t, m, args, steps, less, tail⟩

end Person.Fast.RightCellReplay.NextPair

namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)

private abbrev M := PairCellReorder.mach
private abbrev R := rightNestSpec

/-- Entry-word facts the repack needs beyond the cut. -/
structure RepackLayout (w : Nat → Word) : Prop where
  stackHi : (w 2).toNat < 0x1000000000000000
  filterZone : ∀ y, (y - w 16).toNat < (w 30 * w 31).toNat → ¬ (zoneR (w 2) 0 2384).mem y
  filterNoWrap : (w 16).toNat + (w 30 * w 31).toNat ≤ 2 ^ 64

/-- Two filter rows inside a non-wrapping filter array that misses the stack window lie
wholly on one side of it. -/
theorem rows_side {sp f c d p : Word}
    (zoneFree : ∀ y, (y - f).toNat < (c * d).toNat → ¬ (zoneR sp 0 2384).mem y)
    (noWrapF : f.toNat + (c * d).toNat ≤ 2 ^ 64)
    (stackHi : sp.toNat < 0x1000000000000000)
    (hc : c.toNat ≤ 256) (hd : d.toNat ≤ 256) (dpos : 0 < d.toNat)
    (lane : 2 * (p.toNat + 1) + 2 ≤ c.toNat) :
    (f + 2#64 * (p + 1#64) * d + 2#64 * d ≤ sp ∨ sp + 2384 ≤ f + 2#64 * (p + 1#64) * d) ∧
      f + 2#64 * (p + 1#64) * d ≤ f + 2#64 * (p + 1#64) * d + 2#64 * d - 1 := by
  have hp1 : (p + 1#64).toNat = p.toNat + 1 := by
    rw [BitVec.toNat_add]
    change (p.toNat + 1) % 2 ^ 64 = _
    omega
  have h2p : (2#64 * (p + 1#64)).toNat = 2 * (p.toNat + 1) := by
    rw [BitVec.toNat_mul, hp1]
    change 2 * (p.toNat + 1) % 2 ^ 64 = _
    omega
  have prodBound : 2 * (p.toNat + 1) * d.toNat ≤ 256 * 256 :=
    Nat.mul_le_mul (by omega) hd
  have ho : (2#64 * (p + 1#64) * d).toNat = 2 * (p.toNat + 1) * d.toNat := by
    rw [BitVec.toNat_mul, h2p]
    exact Nat.mod_eq_of_lt (by omega)
  have cdBound : c.toNat * d.toNat ≤ 256 * 256 := Nat.mul_le_mul hc hd
  have hcd : (c * d).toNat = c.toNat * d.toNat := by
    rw [BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt (by omega)
  have h2d : (2#64 * d).toNat = 2 * d.toNat := by
    rw [BitVec.toNat_mul]
    change 2 * d.toNat % 2 ^ 64 = _
    omega
  have key : 2 * (p.toNat + 1) * d.toNat + 2 * d.toNat ≤ c.toNat * d.toNat := by
    have h := Nat.mul_le_mul_right d.toNat lane
    rw [Nat.add_mul] at h
    exact h
  generalize 2#64 * (p + 1#64) * d = o at ho ⊢
  generalize 2#64 * d = e at h2d ⊢
  generalize c * d = cd at hcd zoneFree noWrapF
  generalize 2 * (p.toNat + 1) * d.toNat = O at ho key
  generalize c.toNat * d.toNat = CD at hcd key
  have hF : (f + o).toNat = f.toNat + O := by
    rw [BitVec.toNat_add, ho]
    omega
  have inZone : ∀ y : Word, sp.toNat ≤ y.toNat → y.toNat < sp.toNat + 2384 →
      (zoneR sp 0 2384).mem y := by
    intro y lo hi
    change (y - (sp - 0#64)).toNat < 0 + 2384
    rw [BitVec.sub_zero]
    bv_omega
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge (f + o).toNat sp.toNat with below | above
    · left
      have sum : f.toNat + O + 2 * d.toNat ≤ sp.toNat := by
        apply Nat.le_of_not_gt
        intro over
        apply zoneFree sp _ (inZone sp (Nat.le_refl _) (by omega))
        rw [hcd]
        have : (sp - f).toNat = sp.toNat - f.toNat := by bv_omega
        omega
      apply BitVec.le_def.mpr
      rw [BitVec.toNat_add, hF, h2d]
      omega
    · right
      have far : sp.toNat + 2384 ≤ f.toNat + O := by
        apply Nat.le_of_not_gt
        intro near
        apply zoneFree (f + o) _ (inZone (f + o) above (by omega))
        rw [hcd]
        have : (f + o - f).toNat = O := by
          rw [show f + o - f = o by bv_omega, ho]
        omega
      apply BitVec.le_def.mpr
      rw [hF]
      have : (sp + 2384#64).toNat = sp.toNat + 2384 := by bv_omega
      change (sp + 2384#64).toNat ≤ _
      omega
  · apply BitVec.le_def.mpr
    have : (f + o + e - 1).toNat = (f + o).toNat + 2 * d.toNat - 1 := by
      have one : 1 ≤ e.toNat := by omega
      have fits : (f + o).toNat + e.toNat ≤ 2 ^ 64 := by omega
      bv_omega
    omega


/-- A stack slot outside the two pack stores keeps its word across the pack edge. -/
theorem slot_at_pack {u t : State}
    (args : RightCellReplay.NextPair.PackArguments u t) (off : Word)
    (outside : off.toNat + 8 ≤ 80 ∨ 96 ≤ off.toNat)
    (small : off.toNat + 8 ≤ 136) :
    loadVal .ld t.mem (t.reg 2 + off) = loadVal .ld u.mem (u.reg 2 + off) := by
  rw [args.stack, args.memory]
  apply NoCompiler.Rel.loadVal_congr .ld
  apply Machine.readLE_congr
  intro i hi
  change i < 8 at hi
  have index : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Machine.writeLE_other, Machine.writeLE_other]
  · change 8 ≤ (u.reg 2 + off + BitVec.ofNat 64 i - (u.reg 2 + 80#64)).toNat
    bv_omega
  · change 8 ≤ (u.reg 2 + off + BitVec.ofNat 64 i - (u.reg 2 + 88#64)).toNat
    bv_omega

/-- The word the pack edge stores at `sp + off` (`off` is 80 or 88). -/
private theorem stored_at_pack {u t : State}
    (args : RightCellReplay.NextPair.PackArguments u t) :
    loadVal .ld t.mem (t.reg 2 + 80) = loadVal .ld u.mem (u.reg 2 + 80#64) + 2#64 ∧
      loadVal .ld t.mem (t.reg 2 + 88) = loadVal .ld u.mem (u.reg 2 + 88#64) + 2#64 := by
  rw [args.stack, args.memory]
  constructor
  · change read64 _ (u.reg 2 + BitVec.ofNat 64 80) = _
    rw [read64_writeLE_other _ _ _ (by decide) (by decide) (by decide)]
    exact read64_writeLE_same _ _ _
  · change read64 _ (u.reg 2 + BitVec.ofNat 64 88) = _
    exact read64_writeLE_same _ _ _

/-- The pair-boundary facts at the cut, in Nat. -/
private theorem pair_bounds {ρ : Env} {N k : Nat} {s : State} (atCut : RightCutAt ρ N k s) :
    (ρ.w 39).toNat < 128 ∧ (ρ.w 30).toNat ≤ 256 ∧ (ρ.w 30).toNat % 2 = 0 ∧
      8 ≤ (ρ.w 31).toNat ∧ (ρ.w 31).toNat ≤ 256 ∧ 0 < (ρ.w 41).toNat := by
  have facts := atCut.cut.2.2.2.2.2.2.2.2.2.2
  have pair := facts (.br .bltu (.var 39) (.lit 128)) (by decide +kernel)
  have ch := facts (.bnot (.br .bltu (.lit 256) (.var 30))) (by decide +kernel)
  have pixel := facts (.br .bltu (.var 40) (.var 41)) (by decide +kernel)
  have evenChan := facts (.br .beq (.rop .and (.var 30) (.lit 1)) (.lit 0)) (by decide +kernel)
  have positive := facts (.bnot (.br .bltu (.var 42) (.lit 1))) (by decide +kernel)
  have bounded := facts (.bnot (.br .bltu (.lit 32) (.var 42))) (by decide +kernel)
  have size := facts (.br .beq (.var 31) (.rop .mul (.lit 8) (.var 42))) (by decide +kernel)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, Tm.W_rop, evalBr, evalR, BitVec.ult,
    Bool.not_eq_true', beq_iff_eq] at pair ch pixel evenChan positive bounded size
  have p : 1 ≤ (ρ.w 42).toNat := Nat.le_of_not_gt (of_decide_eq_false positive)
  have b : (ρ.w 42).toNat ≤ 32 := Nat.le_of_not_gt (of_decide_eq_false bounded)
  have sized : (ρ.w 31).toNat = 8 * (ρ.w 42).toNat := by
    rw [size, BitVec.toNat_mul]
    change (8 * (ρ.w 42).toNat) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have even : (ρ.w 30).toNat % 2 = 0 := by
    have h := congrArg BitVec.toNat evenChan
    rw [BitVec.toNat_and] at h
    change (ρ.w 30).toNat &&& 1 = 0 at h
    rw [Nat.and_one_is_mod] at h
    exact h
  exact ⟨of_decide_eq_true pair, Nat.le_of_not_gt (of_decide_eq_false ch), even,
    by omega, by omega, Nat.zero_lt_of_lt (of_decide_eq_true pixel)⟩

/-- **The repack step**, from the entry-word layout. -/
theorem right_next_pair_step {w : Nat → Word} {N : Nat} (layout : RepackLayout w) :
    RightNextPairStep w N := by
  intro ρ k s u n finish atCut shared pair regs steps tail pc zero more cells
  obtain ⟨pairLt, chLe, chEven, depthGe, depthLe, pixelsPos⟩ := pair_bounds atCut
  have oldRegs := atCut.cut.2.2.2.2.2.2.1
  have sp : s.reg 2 = ρ.w 2 := oldRegs (2, .var 2) (by decide +kernel)
  have keptSP : u.reg 2 = s.reg 2 := regs.1 2 (by decide)
  have spU : u.reg 2 = ρ.w 2 := keptSP.trans sp
  have w2 : ρ.w 2 = w 2 := shared 2 (by decide)
  have depthS : s.reg 26 = ρ.w 31 := oldRegs (26, .var 31) (by decide +kernel)
  have depthU : u.reg 26 = ρ.w 31 := (regs.1 26 (by decide)).trans depthS
  have live : u.exit = none := regs.2.2.2.1
  have ra : aligned (u.reg 1) 4 := regs.2.2.2.2
  -- saved words after the pair
  have saved := fun (q : Word × Tm) (h : q ∈ _) =>
    pair_saved_word (q := q) atCut pair regs cells h
  have s16 : loadVal .ld u.mem (u.reg 2 + 16) = ρ.w 41 := saved (16, .var 41) (by decide +kernel)
  have s24 : loadVal .ld u.mem (u.reg 2 + 24) = ρ.w 31 := saved (24, .var 31) (by decide +kernel)
  have s32 : loadVal .ld u.mem (u.reg 2 + 32) = ρ.w 11 := saved (32, .var 11) (by decide +kernel)
  have s40 : loadVal .ld u.mem (u.reg 2 + 40) = ρ.w 12 := saved (40, .var 12) (by decide +kernel)
  have s48 : loadVal .ld u.mem (u.reg 2 + 48) = ρ.w 14 := saved (48, .var 14) (by decide +kernel)
  have s56 : loadVal .ld u.mem (u.reg 2 + 56) = 2#64 * ρ.w 31 :=
    saved (56, .rop .mul (.lit 2) (.var 31)) (by decide +kernel)
  have s64 : loadVal .ld u.mem (u.reg 2 + 64) = ρ.w 41 := saved (64, .var 41) (by decide +kernel)
  have s72 : loadVal .ld u.mem (u.reg 2 + 72) = ρ.w 16 + 2#64 * ρ.w 39 * ρ.w 31 :=
    saved (72, .rop .add (.var 16) (.rop .mul (.rop .mul (.lit 2) (.var 39)) (.var 31)))
      (by decide +kernel)
  have s80 : loadVal .ld u.mem (u.reg 2 + 80) = ρ.w 29 + 2#64 * ρ.w 39 + 1#64 :=
    saved (80, .rop .add (.rop .add (.var 29) (.rop .mul (.lit 2) (.var 39))) (.lit 1))
      (by decide +kernel)
  have s88 : loadVal .ld u.mem (u.reg 2 + 88) = 2#64 * ρ.w 39 :=
    saved (88, .rop .mul (.lit 2) (.var 39)) (by decide +kernel)
  have s112 : loadVal .ld u.mem (u.reg 2 + 112) = ρ.w 42 := saved (112, .var 42) (by decide +kernel)
  have s128 : loadVal .ld u.mem (u.reg 2 + 128) = ρ.w 30 := saved (128, .var 30) (by decide +kernel)
  -- the pair guard: another pair remains
  have remaining := right_pair_guard_from_cut atCut pair regs zero cells
  have moreU : RightCellReplay.NextPair.pairRemains u = true :=
    remaining.trans (decide_eq_true more)
  have twoPairs : 2 * (ρ.w 39).toNat + 2 < (ρ.w 30).toNat := by
    have h := moreU
    unfold RightCellReplay.NextPair.pairRemains at h
    rw [show (88#64 : Word) = 88 from rfl, s88, show (128#64 : Word) = 128 from rfl, s128] at h
    have lhs : (2#64 * ρ.w 39 + 2#64).toNat = 2 * (ρ.w 39).toNat + 2 := by bv_omega
    have hi := of_decide_eq_true h
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [lhs]; omega),
      BitVec.toInt_eq_toNat_of_lt (by omega : 2 * (ρ.w 30).toNat < 2 ^ 64), lhs] at hi
    omega
  have signedDepth : (0#64).slt (u.reg 26) = true := by
    rw [depthU]
    change decide ((0 : Int) < (ρ.w 31).toInt) = true
    rw [BitVec.toInt_eq_toNat_of_lt (by omega : 2 * (ρ.w 31).toNat < 2 ^ 64)]
    exact decide_eq_true (by omega)
  -- the map's side conditions
  have rows := rows_side (sp := ρ.w 2) (f := ρ.w 16) (c := ρ.w 30) (d := ρ.w 31) (p := ρ.w 39)
    (by
      intro y hy
      rw [w2]
      rw [shared 16 (by decide), shared 30 (by decide), shared 31 (by decide)] at hy
      exact layout.filterZone y hy)
    (by
      rw [shared 16 (by decide), shared 30 (by decide), shared 31 (by decide)]
      exact layout.filterNoWrap)
    (by rw [w2]; exact layout.stackHi) chLe depthLe (by omega) (by omega)
  have filterSum : loadVal .ld u.mem (u.reg 2 + 72#64) + loadVal .ld u.mem (u.reg 2 + 56#64) =
      ρ.w 16 + 2#64 * (ρ.w 39 + 1#64) * ρ.w 31 := by
    change loadVal .ld u.mem (u.reg 2 + 72) + loadVal .ld u.mem (u.reg 2 + 56) = _
    rw [s72, s56, BitVec.mul_add, BitVec.add_mul, BitVec.mul_one, BitVec.add_assoc]
  have side : (loadVal .ld u.mem (u.reg 2 + 72#64) +
      loadVal .ld u.mem (u.reg 2 + 56#64)) + 2#64 * u.reg 26 ≤ u.reg 2 ∨
      u.reg 2 + 2384 ≤ loadVal .ld u.mem (u.reg 2 + 72#64) +
        loadVal .ld u.mem (u.reg 2 + 56#64) := by
    rw [filterSum, depthU, spU]
    exact rows.1
  have noWrap : loadVal .ld u.mem (u.reg 2 + 72#64) + loadVal .ld u.mem (u.reg 2 + 56#64) ≤
      (loadVal .ld u.mem (u.reg 2 + 72#64) + loadVal .ld u.mem (u.reg 2 + 56#64)) +
        2#64 * u.reg 26 - 1 := by
    rw [filterSum, depthU]
    exact rows.2
  have depthSlot : loadVal .ld u.mem (u.reg 2 + 24#64) = u.reg 26 := s24.trans depthU.symm
  have positive : (0 : Word) < u.reg 26 := by
    rw [depthU]; apply BitVec.lt_def.mpr; change 0 < (ρ.w 31).toNat; omega
  have bound : u.reg 26 ≤ 256 := by
    rw [depthU]; apply BitVec.le_def.mpr; change (ρ.w 31).toNat ≤ 256; exact depthLe
  have stack : u.reg 2 < 0x1000000000000000 := by
    rw [spU, w2]; apply BitVec.lt_def.mpr; exact layout.stackHi
  -- the pack edge, the map, and the suffix
  obtain ⟨t, m1, ⟨args, kept⟩, steps1, less1, tail1⟩ :=
    RightCellReplay.NextPair.pack_arguments_kept pc live ra signedDepth moreU tail
  obtain ⟨p, entry⟩ := RightCellReplay.NextPair.repeated_map_entry args depthSlot positive bound
    stack side noWrap ra
  have raT : aligned (t.reg 1) 4 := args.link.symm ▸ ra
  have heightT : Person.Conv.FastPath.Prelude.InitialMap.HasHeight (t.reg 2) t.mem := by
    intro zero'
    have same := slot_at_pack args 64 (by decide) (by decide)
    rw [same, s64] at zero'
    rw [zero'] at pixelsPos
    exact absurd pixelsPos (by decide)
  obtain ⟨v, m2, head, steps2, less2, tail2⟩ :=
    RightCellReplay.NextPair.repack_to_pixel entry heightT raT tail1
  -- the map's entry words
  have pins : t.reg 16 = p.w 34 ∧ t.reg 26 = p.w 35 := by
    obtain ⟨r, headJ, _, _, _, _, pin, _⟩ := entry.inv
    have regsJ := headJ.2.2.2.2.2.2.1
    exact ⟨(regsJ (16, .var 34) (by decide +kernel)).trans (pin 34 (by decide +kernel)),
      (regsJ (26, .var 35) (by decide +kernel)).trans (pin 35 (by decide +kernel))⟩
  have filter : ρ.w 16 + 2#64 * (ρ.w 39 + 1#64) * ρ.w 31 = p.w 34 := by
    rw [← pins.1, args.filterBase, filterSum]
  have depth : ρ.w 31 = p.w 35 := by
    rw [← pins.2, args.depth, depthU]
  have stores := stored_at_pack args
  have keep (r : Nat) (hr : r ∈ RightCellReplay.NextPair.packKept)
      (hu : r ∈ RightCellReplay.Advance.unchanged) : Rel.regN t r = Rel.regN s r :=
    (kept r hr).trans (regs.1 r hu)
  have savedT : RepackSaved ρ t := {
    stack := args.stack.trans spU
    pixels₁ := (slot_at_pack args 16 (by decide) (by decide)).trans s16
    depth := (slot_at_pack args 24 (by decide) (by decide)).trans s24
    multiplier := (slot_at_pack args 32 (by decide) (by decide)).trans s32
    shift := (slot_at_pack args 40 (by decide) (by decide)).trans s40
    input := (slot_at_pack args 48 (by decide) (by decide)).trans s48
    twoDepth := (slot_at_pack args 56 (by decide) (by decide)).trans s56
    pixels₂ := (slot_at_pack args 64 (by decide) (by decide)).trans s64
    output := by
      rw [stores.1, show (80#64 : Word) = 80 from rfl, s80]
      bv_omega
    channel := by
      rw [stores.2, show (88#64 : Word) = 88 from rfl, s88]
      bv_omega
    chunks := (slot_at_pack args 112 (by decide) (by decide)).trans s112
    channels := (slot_at_pack args 128 (by decide) (by decide)).trans s128
    bias := (keep 24 (by decide) (by decide)).trans (oldRegs (24, .var 17) (by decide +kernel))
    firstParam := (keep 25 (by decide) (by decide)).trans (oldRegs (25, .var 13) (by decide +kernel))
    secondParam := (keep 27 (by decide) (by decide)).trans (oldRegs (27, .var 15) (by decide +kernel))
    thirdParam := (keep 9 (by decide) (by decide)).trans (oldRegs (9, .var 10) (by decide +kernel)) }
  have regsV := regs_of_repack savedT head depth.symm
  have slotsV := slots_of_repack savedT head filter
  have pairNext : (ρ.w 39 + 1#64).toNat < 128 := by bv_omega
  have laneNext : (2#64 * (ρ.w 39 + 1#64) + 1#64).toNat < (ρ.w 30).toNat := by
    have : (2#64 * (ρ.w 39 + 1#64) + 1#64).toNat = 2 * (ρ.w 39).toNat + 3 := by bv_omega
    omega
  have inv := next_pair_inv_of_slots atCut shared pair zero entry head
    (args.stack.trans spU).symm savedT.pixels₁ filter depth pixelsPos pairNext laneNext regsV slotsV
  -- the segment: steps, write frame, and the model
  have segment := right_pair_segment (w := w) (N := N) (k := k) steps pair
  have frameV : ∀ x, ¬ R.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w x → v.mem x = u.mem x := by
    intro x outside
    have off : 2184 ≤ (x - w 2).toNat := by
      apply Nat.le_of_not_gt
      intro near
      apply outside
      change (x - (w 2 - (0 : Word))).toNat < 2184
      rw [show w 2 - (0 : Word) = w 2 from BitVec.sub_zero _]
      exact near
    have tSP : t.reg 2 = w 2 := (args.stack.trans spU).trans w2
    have mapped : v.mem x = t.mem x := by
      apply head.frame x
      rintro ⟨r, hr, hm⟩
      simp only [Person.Conv.FastPath.Prelude.InitialMap.scratch, Person.Conv.FastPath.Prelude.InitialMap.packRegion, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · change (x - (t.reg 2 + 72)).toNat < 56 at hm
        rw [tSP] at hm
        bv_omega
      · have base := head.baseEq
        have nn := head.bound
        change (x - Person.Conv.FastPath.Prelude.InitialMap.J.base.W p).toNat < 8 * (Person.Conv.FastPath.Prelude.InitialMap.J.NN p).toNat at hm
        rw [base, tSP] at hm
        generalize (Person.Conv.FastPath.Prelude.InitialMap.J.NN p).toNat = q at hm nn
        bv_omega
    rw [mapped, args.memory, Machine.writeLE_other, Machine.writeLE_other]
    · rw [spU, w2]
      bv_omega
    · rw [spU, w2]
      bv_omega
  refine ⟨v, m2, Nat.lt_trans less2 less1, tail2, ⟨steps.trans (steps1.trans steps2), ?_,
    u, pair, frameV⟩, inv, ?_⟩
  · intro x out scratch
    exact (frameV x scratch).trans (segment.2.1 x out scratch)
  · rw [head.link, args.link]
    exact ra

/-- **visitsR**, from the entry layout. -/
theorem right_visitsP_full {entry : State} {N : Nat}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F entry) (guard : Person.ConvGuard.Guard entry)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x)
    (entrySP : aligned (entry.reg 2) 16)
    (repack : RepackLayout (FirstCellInputs.blockWords entry)) :
    VisitsP R cRcF (FirstCellInputs.blockWords entry) N
      (rightFrameModel (FirstCellInputs.blockWords entry)) (fun u => aligned (u.reg 1) 4) :=
  right_visitsP pre guard layout entrySP (right_next_pair_step repack)

end Person.Program.Linux
