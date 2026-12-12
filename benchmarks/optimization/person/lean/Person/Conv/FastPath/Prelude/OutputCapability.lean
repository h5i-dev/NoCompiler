import Person.Conv.FastPath.CandidatePre
import Person.Conv.Guard.Spec
import Person.Conv.Arithmetic.OutputGaps
open NoCompiler.ISA.RV64

/-! Identify the concrete output byte span in the existing typed
convolution entry contract. -/
namespace Person.Conv.FastPath.Prelude.OutputCapability
open NoCompiler NoCompiler.Rel NoCompiler.Machine NoCompiler.Typed NoCompiler.ISA.RV64.Typed NoCompiler.Logic
open Person.Conv.FastPath.CandidatePre (σL)
open Person.ConvGuard (H W OD outP)

private def output : Cap := σL.entryCaps[10]'(by decide)

private theorem output_eq : output =
    { guard := .tt, kind := .bytes ⟨⟨0, [(1, 10)]⟩, ⟨0, [(1, 18)]⟩, .rw, false, []⟩ } :=
  rfl

private theorem pointer {ι : Val} {v : Word} {i : Nat} (h : HasInt ι v ⟨0, [(1, i)]⟩) :
    v = BitVec.ofInt 64 (ι i) := by
  have hr := h
  simp [HasInt, IExpr.eval] at hr
  have lt := v.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  omega

private theorem output_address {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s) : outP s = BitVec.ofInt 64 (ι 10) := by
  obtain ⟨regs, _, values, _⟩ := pre
  have slots := values _ Person.Conv.FastPath.CandidatePre.cSA_mem
  rw [Person.Conv.FastPath.CandidatePre.cSA_eq] at slots
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at slots
  obtain ⟨_, _, _, _, ⟨_, output⟩⟩ := slots
  have sp := pointer (regs (2, ⟨0, [(1, 7)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have addr : BitVec.ofInt 64 (ι 7 + 16) = s.reg 2 + 16 := by
    rw [sp, BitVec.ofInt_add]
    rfl
  rw [addr] at output
  exact pointer output

/-- Identify the exact writable capability and its nonwrapping span. -/
private theorem output_footprint {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s) :
    0 < H s * W s * OD s ∧ (outP s).toNat + H s * W s * OD s ≤ 2 ^ 64 ∧
      ∀ x, (⟨outP s, H s * W s * OD s⟩ : Region).mem x ↔ output.fp ι F x := by
  have outAddr := output_address pre
  obtain ⟨regs, constraints, valid, _⟩ := pre
  simp [σL, Person.Conv.FinalImage.σL, Export.conv_orig_rq_typed.sig_conv_orig, Constr.holds,
    Constr.eval, IExpr.eval] at constraints
  obtain ⟨-, -, -, -, -, -, -, h11, h12, -, h14, product, -, -, volume, -⟩ := constraints
  have input := valid _ (List.getElem_mem (show 3 < σL.entryCaps.length by decide))
  have filter := valid _ (List.getElem_mem (show 5 < σL.entryCaps.length by decide))
  rw [Person.Conv.FastPath.CandidatePre.c3_eq] at input
  rw [Person.Conv.FastPath.CandidatePre.c5_eq] at filter
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at input filter
  have r13 := regs (13, ⟨0, [(1, 3)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  have r15 := regs (15, ⟨0, [(1, 5)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  simp [HasInt, IExpr.eval] at r13 r15
  obtain ⟨a0, a24, -, ⟨_, hlo11, hhi11, hf11⟩, ⟨_, hlo12, hhi12, hf12⟩, -⟩ := input
  obtain ⟨b0, b24, ⟨_, hlo14, hhi14, hf14⟩, -⟩ := filter
  have eH : (H s : Int) = ι 11 :=
    Person.Conv.FastPath.CandidatePre.field32 (r := 13) (by decide) r13 a0 a24 (by decide) hf11 (by omega) hhi11
  have eW : (W s : Int) = ι 12 :=
    Person.Conv.FastPath.CandidatePre.field32 (r := 13) (by decide) r13 a0 a24 (by decide) hf12 (by omega) hhi12
  have eOD : (OD s : Int) = ι 14 :=
    Person.Conv.FastPath.CandidatePre.field32 (r := 15) (by decide) r15 b0 b24 (by decide) hf14 (by omega) hhi14
  have countInt : ((H s * W s * OD s : Nat) : Int) = ι 18 := by
    push_cast
    rw [eH, eW, ← product, eOD, ← volume]
  have count : (ι 18).toNat = H s * W s * OD s :=
    (congrArg Int.toNat countInt).symm
  have cap := valid output (List.getElem_mem _)
  rw [output_eq] at cap
  simp [Cap.valid, Constr.holds, Constr.eval, IExpr.eval] at cap
  obtain ⟨pos, _, bound⟩ := cap
  have nonempty : 0 < ι 18 := by
    have a : 0 < H s := by omega
    have b : 0 < W s := by omega
    have c : 0 < OD s := by omega
    rw [← countInt]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos a b) c
  have positive : 0 < H s * W s * OD s := by omega
  refine ⟨positive, ?_, ?_⟩
  · rw [outAddr, ← count, BitVec.toNat_ofInt]
    omega
  · intro x
    rw [output_eq]
    simp only [Cap.fp, Cap.regions, BytesCap.region, Constr.eval, ite_true, List.mem_singleton,
      exists_eq_left, IExpr.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.one_mul, Int.add_zero, Int.zero_add]
    rw [← outAddr, count]

/-- The exact output byte span misses the existing typed call frame. -/
theorem output_range {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s)
    (layout : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x) :
    0 < H s * W s * OD s ∧ (outP s).toNat + H s * W s * OD s ≤ 2 ^ 64 ∧
      (∀ x, (⟨outP s, H s * W s * OD s⟩ : Region).mem x →
        ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x) := by
  obtain ⟨positive, noWrap, footprint⟩ := output_footprint pre
  exact ⟨positive, noWrap, fun x inside =>
    layout output (List.getElem_mem _) x ((footprint x).mp inside)⟩

/-- Bytes in every other capability miss the writable output. This
covers input, filter, bias, multiplier, and shift reads independently
of their addresses relative to the stack or the output. -/
theorem output_separate_from_source {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s) {i : Nat} (inside : i < σL.entryCaps.length)
    (distinct : i ≠ 10) {x : Word}
    (source : (σL.entryCaps[i]'inside).fp ι F x) :
    ¬ (⟨outP s, H s * W s * OD s⟩ : Region).mem x := by
  intro hit
  have separated := pre.2.2.2.1 10 i (by decide) inside (Ne.symm distinct) (by decide)
  exact separated x ((output_footprint pre).2.2 x |>.mp hit) source

#print axioms output_separate_from_source

/-- Transport the typed byte span to a block valuation once the prelude
has identified its output pointer, stack base, and tensor length. -/
theorem output_range_at_cut {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    {base stack : Word} {count : Nat}
    (pre : σL.Pre T ι F s)
    (layout : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (basePin : base = outP s) (stackPin : stack = s.reg 2 - 2384#64)
    (countPin : count = H s * W s * OD s) :
    0 < count ∧ base.toNat + count ≤ 2 ^ 64 ∧
      (∀ x, (⟨base, count⟩ : Region).mem x → ¬ (⟨stack, 2384⟩ : Region).mem x) := by
  rw [basePin, stackPin, countPin]
  exact output_range pre layout

/-- The two modular gaps are sufficient for the byte-frame query and
also cover a nonwrapping output that ends exactly at the address limit. -/
theorem gaps_at_cut {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    {base stack : Word} {count : Nat}
    (pre : σL.Pre T ι F s)
    (layout : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (basePin : base = outP s) (stackPin : stack = s.reg 2 - 2384#64)
    (countPin : count = H s * W s * OD s) :
    2384 ≤ (base - stack).toNat ∧ count ≤ (stack - base).toNat := by
  obtain ⟨positive, _, disjoint⟩ := output_range_at_cut pre layout basePin stackPin countPin
  exact Person.Conv.Arithmetic.OutputGaps.gaps_of_disjoint positive disjoint

#print axioms gaps_at_cut
#print axioms output_range_at_cut
#print axioms output_range
end Person.Conv.FastPath.Prelude.OutputCapability
