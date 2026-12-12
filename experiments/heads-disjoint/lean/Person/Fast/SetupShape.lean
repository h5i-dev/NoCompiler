import Person.Fast.PackEntryInputs
import Person.Fast.FilterClear
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Transport the input-shape fields across the checked candidate setup. -/
namespace Person.Fast.SetupShape
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Typed
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)
open Person.Conv.FastPath.CandidatePre (σL σB)

private theorem setupFrame :
    ((play RSetup.code Drc RSetup.cuts RSetup.fuel RSetup.entry [] RSetup.tree).getD []).all
      (fun o => (o.1.pc == some 0x10e31c) && (get o.1 13 == .var 13) &&
        (get o.1 16 == .var 16) && (get o.1 1 == .var 1) &&
        (get o.1 2 == nf (.rop .sub (.var 2) (.lit 2288))) &&
        (base o.1.mem == .mvar 0) &&
        (stores o.1.mem).all (fun p => inZone 2288 p.1 p.2)) = true := by decide +kernel

private theorem setupArgs :
    ((play RSetup.code Drc RSetup.cuts RSetup.fuel RSetup.entry [] RSetup.tree).getD []).all
      (fun o => (List.range 7).all (fun i => get o.1 (10 + i) == .var (10 + i))) = true := by
  decide +kernel

/-- The real candidate setup keeps the input-shape and filter registers
and writes only within the body signature's 2288-byte stack. -/
theorem setup_input_frame {s finish : State} {n : Nat}
    (pc : s.pc = 0x10e2e0) (live : s.exit = none)
    (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) n s finish) :
    ∃ u m, (u.pc = 0x10e31c ∧ u.exit = none ∧ u.reg 1 = s.reg 1 ∧
      u.reg 13 = s.reg 13 ∧ u.reg 16 = s.reg 16 ∧
      u.reg 2 = s.reg 2 - 2288 ∧
      (∀ i, i < 7 → Rel.regN u (10 + i) = Rel.regN s (10 + i)) ∧
      (∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2288).mem x → u.mem x = s.mem x)) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) m u finish ∧ m < n := by
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s RSetup.entry pc live trivial
  refine applyPlan PersonFinalMatches.setup setupPlan rep link ?_ run ?_
  · intro f hf
    cases hf
  · intro o member _ u hu
    have check := List.all_eq_true.mp setupFrame o member
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨⟨⟨⟨⟨⟨cut, shape⟩, filter⟩, linkTerm⟩, sp⟩, baseMem⟩, writes⟩ := check
    have r13 := hu.2.2.1 13 (by decide)
    have r16 := hu.2.2.1 16 (by decide)
    have r2 := hu.2.2.1 2 (by decide)
    have ra := hu.2.2.1 1 (by decide)
    rw [linkTerm] at ra
    rw [shape] at r13
    rw [filter] at r16
    rw [sp, nf_W] at r2
    refine ⟨pc_of_output hu cut, hu.2.1, ra, r13, r16, r2, ?_, ?_⟩
    · intro i hi
      have pins := List.all_eq_true.mp setupArgs o member
      have h := hu.2.2.1 (10 + i) (by omega)
      rw [beq_iff_eq.mp (List.all_eq_true.mp pins i (List.mem_range.mpr hi))] at h
      simpa only [Tm.W_var, Gen.entryEnv, Gen.regN, if_pos (show 10 + i < 32 by omega),
        Person.Fast.PersonFullUse.mach, NoCompiler.ISA.RV64.Rel.Lowered.machU, NoCompiler.ISA.RV64.Rel.Lowered.mach] using h
    · intro x outside
      let ρ := Gen.entryEnv (M := mach cRcF) s
      have mem : u.mem = o.1.mem.M ρ := hu.2.2.2.2.1
      rw [mem, M_of_not_stores, baseMem]
      · rfl
      · intro p hm
        apply Nat.le_of_not_gt
        intro hit
        exact outside (NoCompiler.Rel.inZone_sound ρ (List.all_eq_true.mp writes p hm) hit)

private def inputShape : Cap := σL.entryCaps[3]'(by decide)

private theorem inputShape_mem : inputShape ∈ σB.entryCaps := by
  rw [Person.Conv.FastPath.CandidatePre.caps_eq]
  exact List.getElem_mem _

/-- The typed shape footprint includes every byte of height, width and
depth. Its exclusion from the allocated stack is part of the existing
body signature. -/
theorem shape_field_outside {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σB.Pre T ι F s) {off i : Nat} (offBound : off + i < 24) :
    ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2288).mem (s.reg 13 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  obtain ⟨regs, _, _, _, stack, _⟩ := pre
  have r13 := regs (13, ⟨0, [(1, 3)]⟩)
    (by rw [Person.Conv.FastPath.CandidatePre.regs_eq, Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  simp [HasInt, IExpr.eval] at r13
  have pointer : s.reg 13 = BitVec.ofInt 64 (ι 3) := by
    apply BitVec.eq_of_toNat_eq
    change (s.reg 13).toNat = _
    rw [BitVec.toNat_ofInt]
    have lt := (s.reg 13).isLt
    omega
  have byte : inputShape.fp ι F (s.reg 13 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    unfold inputShape
    rw [Person.Conv.FastPath.CandidatePre.c3_eq]
    simp only [Cap.fp, Cap.regions, BytesCap.region, Constr.eval, ite_true, List.mem_singleton, exists_eq_left]
    simp only [IExpr.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.one_mul, Int.add_zero, Int.zero_add]
    rw [pointer]
    change (BitVec.ofInt 64 (ι 3) + BitVec.ofNat 64 off + BitVec.ofNat 64 i -
      BitVec.ofInt 64 (ι 3)).toNat < 24
    rw [show BitVec.ofInt 64 (ι 3) + BitVec.ofNat 64 off + BitVec.ofNat 64 i -
          BitVec.ofInt 64 (ι 3) = BitVec.ofNat 64 (off + i) by rw [BitVec.ofNat_add]; bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact offBound
  simpa only [Person.Conv.FastPath.CandidatePre.stackB] using stack inputShape inputShape_mem _ byte

/-- Read the positive bounded dimensions from the body signature's
shape capability at the actual body entry. -/
theorem shape_dimensions {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σB.Pre T ι F s) :
    let h := (Person.ConvGuard.r32 s.mem (s.reg 13 + 8)).toNat
    let w := (Person.ConvGuard.r32 s.mem (s.reg 13 + 12)).toNat
    let d := (Person.ConvGuard.r32 s.mem (s.reg 13 + 16)).toNat
    1 ≤ h ∧ h ≤ 128 ∧ 1 ≤ w ∧ w ≤ 128 ∧ 8 ≤ d ∧ d ≤ 256 := by
  obtain ⟨regs, hw, valid, _⟩ := pre
  simp [σB, Export.conv_body_rq_typed.sig_nc_conv_body, Constr.holds,
    Constr.eval, IExpr.eval] at hw
  obtain ⟨_, _, _, _, _, _, _, ⟨hLo, hHi⟩, ⟨wLo, wHi⟩, ⟨dLo, dHi⟩, _⟩ := hw
  have fields := valid inputShape inputShape_mem
  unfold inputShape at fields
  rw [Person.Conv.FastPath.CandidatePre.c3_eq] at fields
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at fields
  obtain ⟨a0, a24, _, ⟨_, _, _, fh⟩, ⟨_, _, _, fw⟩, _, _, _, fd⟩ := fields
  have r13 := regs (13, ⟨0, [(1, 3)]⟩)
    (by rw [Person.Conv.FastPath.CandidatePre.regs_eq, Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  simp [HasInt, IExpr.eval] at r13
  have h := Person.Conv.FastPath.CandidatePre.field32 (r := 13) (v := 3) (off := 8) (by decide)
    r13 a0 a24 (by decide) fh (by omega) (by omega)
  have w := Person.Conv.FastPath.CandidatePre.field32 (r := 13) (v := 3) (off := 12) (by decide)
    r13 a0 a24 (by decide) fw (by omega) (by omega)
  have d := Person.Conv.FastPath.CandidatePre.field32 (r := 13) (v := 3) (off := 16) (by decide)
    r13 a0 a24 (by decide) fd (by omega) (by omega)
  change ((Person.ConvGuard.r32 s.mem (s.reg 13 + 8)).toNat : Int) = ι 11 at h
  change ((Person.ConvGuard.r32 s.mem (s.reg 13 + 12)).toNat : Int) = ι 12 at w
  change ((Person.ConvGuard.r32 s.mem (s.reg 13 + 16)).toNat : Int) = ι 13 at d
  change (1 ≤ _ ∧ _ ≤ 128 ∧ 1 ≤ _ ∧ _ ≤ 128 ∧ 8 ≤ _ ∧ _ ≤ 256)
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- These exact shape bytes survive setup and lie outside the pack prefix's
scratch frame. This uses the typed stack exclusion and the checked setup
frame, without ordering the input shape and stack. -/
theorem shape_after_setup {s u : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σB.Pre T ι F s)
    (shape : u.reg 13 = s.reg 13) (sp : u.reg 2 = s.reg 2 - 2288)
    (frame : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2288).mem x → u.mem x = s.mem x)
    (off : Nat) (offBound : off ≤ 20) :
    (∀ i < 4, let x := u.reg 13 + BitVec.ofNat 64 off + BitVec.ofNat 64 i
      x.toNat < (u.reg 2).toNat ∨ (u.reg 2).toNat + 136 ≤ x.toNat) ∧
    Person.ConvGuard.r32 u.mem (u.reg 13 + BitVec.ofNat 64 off) =
      Person.ConvGuard.r32 s.mem (s.reg 13 + BitVec.ofNat 64 off) := by
  have outside (i : Nat) (hi : i < 4) :
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2288).mem
        (u.reg 13 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    rw [shape]
    exact shape_field_outside pre (by omega)
  refine ⟨?_, ?_⟩
  · intro i hi
    let x := u.reg 13 + BitVec.ofNat 64 off + BitVec.ofNat 64 i
    have apart := outside i hi
    change ¬ (x - (s.reg 2 - 2288)).toNat < 2288 at apart
    rw [← sp] at apart
    by_cases below : x.toNat < (u.reg 2).toNat
    · exact .inl below
    · refine .inr (Nat.le_of_not_gt ?_)
      intro hit
      change x.toNat < (u.reg 2).toNat + 136 at hit
      apply apart
      rw [BitVec.toNat_sub, show 2 ^ 64 - (u.reg 2).toNat + x.toNat =
        2 ^ 64 + (x.toNat - (u.reg 2).toNat) by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      omega
  · unfold Person.ConvGuard.r32
    apply congrArg (BitVec.ofNat 32)
    rw [← shape]
    apply Machine.readLE_congr
    intro i hi
    exact frame _ (outside i hi)

private theorem pixels_nonzero (height width : BitVec 32)
    (h0 : 1 ≤ height.toNat) (h1 : height.toNat ≤ 128)
    (w0 : 1 ≤ width.toNat) (w1 : width.toNat ≤ 128) :
    evalRW .mulw (width.signExtend 64) (height.signExtend 64) ≠ 0 := by
  have productBound := Nat.mul_le_mul w1 h1
  have product : (width * height).toNat = width.toNat * height.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have value : evalRW .mulw (width.signExtend 64) (height.signExtend 64) =
      (width * height).signExtend 64 := by
    have wh : width.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
    have hh : height.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
    simp [evalRW, w32, BitVec.signExtend_eq_setWidth_of_msb_false wh,
      BitVec.signExtend_eq_setWidth_of_msb_false hh]
  intro zero
  rw [value] at zero
  have signed := congrArg BitVec.toInt zero
  rw [BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_eq_toNat_of_lt (by rw [product]; omega), product] at signed
  have pos := Nat.mul_pos (by omega : 0 < width.toNat) (by omega : 0 < height.toNat)
  change ((width.toNat * height.toNat : Nat) : Int) = 0 at signed
  omega

/-- Discharge the shape and nonzero saved-pixel-count part of the pack
entry contract from the typed body call and its verified setup frame.
The filter's side of the stack window is `FilterClear` at the body entry. -/
theorem pack_bounds_after_setup {s u : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σB.Pre T ι F s)
    (shape : u.reg 13 = s.reg 13) (sp : u.reg 2 = s.reg 2 - 2288)
    (frame : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2288).mem x → u.mem x = s.mem x)
    (spHigh : u.reg 2 < 0x1000000000000000)
    (filterReg : u.reg 16 = s.reg 16) (clear : FilterClear.FilterClear s) :
    Heads.PackBounds u := by
  obtain ⟨h0, h1, w0, w1, _, d1⟩ := shape_dimensions pre
  obtain ⟨hApart, hEq⟩ := shape_after_setup pre shape sp frame 8 (by decide)
  obtain ⟨wApart, wEq⟩ := shape_after_setup pre shape sp frame 12 (by decide)
  obtain ⟨dApart, dEq⟩ := shape_after_setup pre shape sp frame 16 (by decide)
  change Person.ConvGuard.r32 u.mem (u.reg 13 + 8) = _ at hEq
  change Person.ConvGuard.r32 u.mem (u.reg 13 + 12) = _ at wEq
  change Person.ConvGuard.r32 u.mem (u.reg 13 + 16) = _ at dEq
  have depthEq : NoCompiler.loadVal .lw u.mem (u.reg 13 + 16) =
      NoCompiler.loadVal .lw s.mem (s.reg 13 + 16) := by
    rw [Person.ConvGuard.lw_eq, Person.ConvGuard.lw_eq, dEq]
    rfl
  obtain ⟨side, noWrap⟩ := clear
  have filterSide : u.reg 16 + 2 * NoCompiler.loadVal .lw u.mem (u.reg 13 + 16) ≤ u.reg 2 ∨
      u.reg 2 + 2384 ≤ u.reg 16 := by
    rw [depthEq, filterReg, sp]; exact side
  have filterNoWrap :
      u.reg 16 ≤ u.reg 16 + 2 * NoCompiler.loadVal .lw u.mem (u.reg 13 + 16) - 1 := by
    rw [depthEq, filterReg]; exact noWrap
  refine PackEntryInputs.bounds_of_body_input spHigh ?_ ?_ ?_ filterSide filterNoWrap
  · intro off member i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact hApart i hi
    · exact wApart i hi
    · exact dApart i hi
  · rw [Person.ConvGuard.lw_eq, dEq]
    have hi : (Person.ConvGuard.r32 s.mem (s.reg 13 + 16#64)).toNat ≤ 256 := d1
    have msb : (Person.ConvGuard.r32 s.mem (s.reg 13 + 16#64)).msb = false :=
      BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
    apply BitVec.le_def.mpr
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · rw [Person.ConvGuard.lw_eq, Person.ConvGuard.lw_eq, wEq, hEq]
    exact pixels_nonzero _ _ h0 h1 w0 w1

#print axioms setup_input_frame
#print axioms shape_field_outside
#print axioms shape_dimensions
#print axioms shape_after_setup
#print axioms pack_bounds_after_setup
private theorem channels_after_setup {s u : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σB.Pre T ι F s) (shape : u.reg 15 = s.reg 15)
    (frame : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2288).mem x → u.mem x = s.mem x) :
    1 ≤ (Person.ConvGuard.r32 u.mem (u.reg 15 + 4#64)).toNat ∧
      (Person.ConvGuard.r32 u.mem (u.reg 15 + 4#64)).toNat ≤ 256 := by
  obtain ⟨regs, bounds, valid, _, stack, _⟩ := pre
  simp [σB, Export.conv_body_rq_typed.sig_nc_conv_body, Constr.holds,
    Constr.eval, IExpr.eval] at bounds
  have capMem : σL.entryCaps[5]'(by decide) ∈ σB.entryCaps := by
    rw [Person.Conv.FastPath.CandidatePre.caps_eq]
    exact List.getElem_mem _
  have validShape := valid _ capMem
  rw [Person.Conv.FastPath.CandidatePre.c5_eq] at validShape capMem
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at validShape
  obtain ⟨a0, a24, ⟨_, low, hi, field⟩, _⟩ := validShape
  have rg := regs (15, ⟨0, [(1, 5)]⟩)
    (by rw [Person.Conv.FastPath.CandidatePre.regs_eq, Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  simp [HasInt, IExpr.eval] at rg
  have pin : s.reg 15 = BitVec.ofInt 64 (ι 5) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    have lt := (s.reg 15).isLt
    omega
  have saved : Person.ConvGuard.r32 u.mem (u.reg 15 + 4#64) =
      Person.ConvGuard.r32 s.mem (s.reg 15 + 4#64) := by
    rw [shape]
    unfold Person.ConvGuard.r32
    apply congrArg (BitVec.ofNat 32)
    apply Machine.readLE_congr
    intro i hi
    apply frame
    rw [← Person.Conv.FastPath.CandidatePre.stackB]
    apply stack _ capMem
    rw [pin]
    simp only [Cap.fp, Cap.regions, BytesCap.region, Constr.eval, ite_true, List.mem_singleton,
      exists_eq_left, IExpr.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.one_mul, Int.add_zero, Int.zero_add]
    change (BitVec.ofInt 64 (ι 5) + 4#64 + BitVec.ofNat 64 i - BitVec.ofInt 64 (ι 5)).toNat < 24
    rw [show BitVec.ofInt 64 (ι 5) + 4#64 + BitVec.ofNat 64 i - BitVec.ofInt 64 (ι 5) =
      BitVec.ofNat 64 (4 + i) by rw [BitVec.ofNat_add]; bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have count := Person.Conv.FastPath.CandidatePre.field32 (r := 15) (v := 5) (off := 4)
    (by decide) rg a0 a24 (by decide) field (by omega) hi
  rw [saved]
  change ((Person.ConvGuard.r32 s.mem (s.reg 15 + 4#64)).toNat : Int) = ι 14 at count
  omega

/-- The existing typed body call selects the actual successful RBody
plan. Positive shapes and preservation of those bytes establish both
branches before the initial pack loop. -/
theorem body_selection_after_setup {s u : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σB.Pre T ι F s) (shape : u.reg 13 = s.reg 13) (filterShape : u.reg 15 = s.reg 15)
    (sp : u.reg 2 = s.reg 2 - 2288)
    (frame : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2288).mem x → u.mem x = s.mem x)
    (spHigh : u.reg 2 < 0x1000000000000000) :
    ∀ o ∈ Person.Conv.FastPath.Prelude.InitialMap.bodyOuts,
      o.2.Holds (Gen.entryEnv (M := Person.Conv.FastPath.Prelude.InitialMap.IM) u) → o.1.pc = some 0x10e3f0 := by
  obtain ⟨_, _, _, _, d0, d1⟩ := shape_dimensions pre
  obtain ⟨outside, depth⟩ := shape_after_setup pre shape sp frame 16 (by decide)
  obtain ⟨chan0, chan1⟩ := channels_after_setup pre filterShape frame
  have small : (u.reg 2).toNat < 2 ^ 60 := BitVec.lt_def.mp spHigh
  change Person.ConvGuard.r32 u.mem (u.reg 13 + 16#64) =
    Person.ConvGuard.r32 s.mem (s.reg 13 + 16#64) at depth
  intro o ho holds
  apply PackEntryInputs.successful_body_stop ho holds (by omega) outside
  · rw [depth]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 8) d0
  · rw [depth]
    exact d1
  · exact chan0
  · exact chan1

#print axioms body_selection_after_setup

end Person.Fast.SetupShape
