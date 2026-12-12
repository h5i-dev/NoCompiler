import Person.Conv.FastPath.Prelude.OutputCapability
open NoCompiler.ISA.RV64

/-! Identify the byte spans of the five array arguments in the checked
convolution signature. -/
namespace Person.Fast.OperandRanges
open NoCompiler NoCompiler.Rel NoCompiler.Typed
open Person.Conv.FastPath.CandidatePre (σL)
open Person.ConvGuard (H W D OD biasP outP)

def width (s : State) : Nat → Nat
  | 1 | 2 | 8 => 4 * OD s
  | 4 => H s * W s * D s
  | 6 => OD s * D s
  | _ => 0

def address (s : State) : Nat → Word
  | 1 => s.reg 11
  | 2 => s.reg 12
  | 4 => s.reg 14
  | 6 => s.reg 16
  | 8 => biasP s
  | _ => 0

def arrays : List Nat := [1, 2, 4, 6, 8]

private theorem pointer {ι : Val} {v : Word} {i : Nat} (h : HasInt ι v ⟨0, [(1, i)]⟩) :
    v = BitVec.ofInt 64 (ι i) := by
  have h' := h
  simp [HasInt, IExpr.eval] at h'
  have lt := v.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  omega

set_option maxHeartbeats 900000 in
/-- Each operand span is covered exactly by its typed capability, so it
can be framed against a local store by capability separation. -/
theorem footprint {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s) {i : Nat} (member : i ∈ arrays) :
    ∃ hi : i < σL.entryCaps.length,
      ∀ x, (⟨address s i, width s i⟩ : Region).mem x ↔ (σL.entryCaps[i]'hi).fp ι F x := by
  obtain ⟨regs, constraints, valid, _⟩ := pre
  simp [σL, Person.Conv.FinalImage.σL, Export.conv_orig_rq_typed.sig_conv_orig, Constr.holds,
    Constr.eval, IExpr.eval] at constraints
  obtain ⟨-, -, -, -, -, -, -, _, _, _, _, hw, ni, nf, _, _⟩ := constraints
  have input := valid _ (List.getElem_mem (show 3 < σL.entryCaps.length by decide))
  have filter := valid _ (List.getElem_mem (show 5 < σL.entryCaps.length by decide))
  rw [Person.Conv.FastPath.CandidatePre.c3_eq] at input
  rw [Person.Conv.FastPath.CandidatePre.c5_eq] at filter
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at input filter
  have r13 := regs (13, ⟨0, [(1, 3)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  have r15 := regs (15, ⟨0, [(1, 5)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  simp [HasInt, IExpr.eval] at r13 r15
  obtain ⟨a0, a24, -, ⟨_, hlo11, hhi11, hf11⟩, ⟨_, hlo12, hhi12, hf12⟩, -, hlo13, hhi13, hf13⟩ := input
  obtain ⟨b0, b24, ⟨_, hlo14, hhi14, hf14⟩, -⟩ := filter
  have h : (H s : Int) = ι 11 :=
    Person.Conv.FastPath.CandidatePre.field32 (r := 13) (by decide) r13 a0 a24 (by decide) hf11 (by omega) hhi11
  have w : (W s : Int) = ι 12 :=
    Person.Conv.FastPath.CandidatePre.field32 (r := 13) (by decide) r13 a0 a24 (by decide) hf12 (by omega) hhi12
  have d : (D s : Int) = ι 13 :=
    Person.Conv.FastPath.CandidatePre.field32 (r := 13) (by decide) r13 a0 a24 (by decide) hf13 (by omega) hhi13
  have od : (OD s : Int) = ι 14 :=
    Person.Conv.FastPath.CandidatePre.field32 (r := 15) (by decide) r15 b0 b24 (by decide) hf14 (by omega) hhi14
  have len1 : ((4 * OD s : Nat) : Int) = 4 * ι 14 := by push_cast; rw [od]
  have len4 : ((H s * W s * D s : Nat) : Int) = ι 16 := by
    push_cast
    rw [h, w, d, ← hw, ← ni]
  have len6 : ((OD s * D s : Nat) : Int) = ι 17 := by
    push_cast
    rw [od, d, ← nf]
  have args := valid _ Person.Conv.FastPath.CandidatePre.cSA_mem
  rw [Person.Conv.FastPath.CandidatePre.cSA_eq] at args
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at args
  obtain ⟨_, _, ⟨_, bias⟩, _, _⟩ := args
  have r2 := pointer (regs (2, ⟨0, [(1, 7)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have biasP_eq : biasP s = BitVec.ofInt 64 (ι 8) := by
    change loadVal .ld s.mem (s.reg 2) = BitVec.ofInt 64 (ι 8)
    change s.reg 2 = BitVec.ofInt 64 (ι 7) at r2
    rw [r2]
    exact pointer bias
  simp only [arrays, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, fun x => ?_⟩
    simp only [width, address]
    change _ ↔ Cap.fp ι F ⟨.tt, .bytes _⟩ x
    simp only [Cap.fp, Cap.regions, BytesCap.region, Constr.eval, ite_true, List.mem_singleton,
      exists_eq_left, IExpr.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.one_mul, Int.add_zero, Int.zero_add]
  · rw [pointer (regs (11, ⟨0, [(1, 1)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))]
    rw [← len1]; rfl
  · rw [pointer (regs (12, ⟨0, [(1, 2)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))]
    rw [← len1]; rfl
  · rw [pointer (regs (14, ⟨0, [(1, 4)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))]
    rw [← len4]; rfl
  · rw [pointer (regs (16, ⟨0, [(1, 6)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))]
    rw [← len6]; rfl
  · rw [biasP_eq, ← len1]; rfl

/-- Use the typed footprint to frame an array byte against either the
shared stack allocation or the output, with either address ordering. -/
theorem outside {s : State} {T : TokEnv} {ι : Val} {F : TokFp} {i : Nat}
    (pre : σL.Pre T ι F s)
    (layout : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (member : i ∈ arrays) {x : Word} (read : (⟨address s i, width s i⟩ : Region).mem x) :
    ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x ∧
      ¬ (⟨outP s, H s * W s * OD s⟩ : Region).mem x := by
  obtain ⟨hi, cover⟩ := footprint pre member
  have different : i ≠ 10 := by
    intro eq
    subst i
    exact (by decide : 10 ∉ arrays) member
  exact ⟨layout _ (List.getElem_mem hi) x ((cover x).mp read),
    OutputCapability.output_separate_from_source pre hi different ((cover x).mp read)⟩

/-- The two modular distances express typed array/output separation
without excluding arrays allocated above the output. -/
theorem disjoint_gaps {s : State} {T : TokEnv} {ι : Val} {F : TokFp} {i : Nat}
    (pre : σL.Pre T ι F s) (guard : Person.ConvGuard.Guard s) (member : i ∈ arrays) :
    width s i ≤ (outP s - address s i).toNat ∧
      H s * W s * OD s ≤ (address s i - outP s).toNat := by
  obtain ⟨h0, _, w0, _, d0, _, _, od0, _, _⟩ := (Person.ConvGuard.spec_of_guard s guard).bounds
  have size : 0 < width s i := by
    simp only [arrays, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    all_goals simp only [width]
    · omega
    · omega
    · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    · exact Nat.mul_pos (by omega) (by omega)
    · omega
  have outSize : 0 < H s * W s * OD s :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  obtain ⟨hi, cover⟩ := footprint pre member
  have different : i ≠ 10 := by
    intro eq
    subst i
    exact (by decide : 10 ∉ arrays) member
  have noAlias x (rd : (⟨address s i, width s i⟩ : Region).mem x) :
      ¬ (⟨outP s, H s * W s * OD s⟩ : Region).mem x :=
    OutputCapability.output_separate_from_source pre hi different ((cover x).mp rd)
  constructor
  · apply Nat.le_of_not_gt
    intro hit
    exact noAlias (outP s) hit (by change (outP s - outP s).toNat < _; simpa using outSize)
  · apply Nat.le_of_not_gt
    intro hit
    exact noAlias (address s i) (by change (address s i - address s i).toNat < _; simpa using size) hit

/-- A modular pair of gaps identifies disjoint nonempty byte spans. -/
theorem disjoint_of_gaps {a b x : Word} {na nb : Nat}
    (gapA : na ≤ (b - a).toNat) (gapB : nb ≤ (a - b).toNat)
    (inside : (x - a).toNat < na) : ¬ (x - b).toNat < nb := by
  intro hit
  have na0 : 0 < na := by omega
  have nb0 : 0 < nb := by omega
  have sum : (b - a).toNat + (a - b).toNat = 2 ^ 64 := by bv_omega
  have difference : x - b = (a - b) + (x - a) := by bv_omega
  rw [difference, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at hit
  omega

#print axioms disjoint_gaps
#print axioms footprint
#print axioms outside
end Person.Fast.OperandRanges
