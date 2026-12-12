import Person.Fast.LeftGuardReplay
import Person.Conv.FastPath.Prelude.OutputCapability
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! The original typed entry identifies the shape reads used by the replay
to select the successful left loop head. -/
namespace Person.Fast.LeftTypedHead
open NoCompiler NoCompiler.Rel NoCompiler.Machine NoCompiler.Typed
open Person.Conv.FastPath.CandidatePre (σL)

private def outputShapeCap : Cap := σL.entryCaps[9]'(by decide)

private theorem outputShapeCap_eq : outputShapeCap =
    { guard := .tt, kind := .bytes ⟨⟨0, [(1, 9)]⟩, ⟨24, []⟩, .ro, false, [⟨4, ⟨1, []⟩, false, true⟩, ⟨8, ⟨0, [(1, 11)]⟩, false, true⟩,
        ⟨12, ⟨0, [(1, 12)]⟩, false, true⟩, ⟨16, ⟨0, [(1, 14)]⟩, false, true⟩]⟩ } :=
  rfl

private theorem shapeByte {ι : Val} {F : TokFp} {j : Nat} {c : Cap} {fields}
    (cap : c = { guard := .tt, kind := .bytes ⟨⟨0, [(1, j)]⟩, ⟨24, []⟩, .ro, false, fields⟩ })
    {off i : Nat} (inside : off + i < 24) :
    c.fp ι F (BitVec.ofInt 64 (ι j) + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [cap]
  simp only [Cap.fp, Cap.regions, BytesCap.region, Constr.eval, ite_true,
    List.mem_singleton, exists_eq_left, IExpr.eval, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Int.one_mul, Int.add_zero, Int.zero_add]
  change (BitVec.ofInt 64 (ι j) + BitVec.ofNat 64 off + BitVec.ofNat 64 i -
    BitVec.ofInt 64 (ι j)).toNat < 24
  rw [show BitVec.ofInt 64 (ι j) + BitVec.ofNat 64 off + BitVec.ofNat 64 i -
    BitVec.ofInt 64 (ι j) = BitVec.ofNat 64 (off + i) by rw [BitVec.ofNat_add]; bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact inside

private theorem word_of_hasInt {ι : Val} {v : Word} {j : Nat}
    (reg : HasInt ι v ⟨0, [(1, j)]⟩) :
    v = BitVec.ofInt 64 (ι j) := by
  have h := reg
  simp [HasInt, IExpr.eval] at h
  have lt := v.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  omega

set_option maxHeartbeats 1000000 in
private theorem output_shape {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s) :
    Person.ConvGuard.oshP s = BitVec.ofInt 64 (ι 9) := by
  obtain ⟨regs, _, values, _⟩ := pre
  have slot := values _ Person.Conv.FastPath.CandidatePre.cSA_mem
  rw [Person.Conv.FastPath.CandidatePre.cSA_eq] at slot
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at slot
  obtain ⟨_, _, _, ⟨_, pointer⟩, _⟩ := slot
  have sp := word_of_hasInt (regs (2, ⟨0, [(1, 7)]⟩)
    (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have addr : BitVec.ofInt 64 (ι 7 + 8) = s.reg 2 + 8 := by
    rw [sp, BitVec.ofInt_add]
    rfl
  rw [addr] at pointer
  unfold Person.ConvGuard.oshP Person.ConvGuard.stk
  exact word_of_hasInt pointer

/-- The three shape descriptors are 24-byte capabilities, so their
field addresses cannot wrap around the address space. -/
theorem shape_no_wrap {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s) :
    (Person.ConvGuard.oshP s).toNat + 24 ≤ 2 ^ 64 ∧
    (s.reg 13).toNat + 24 ≤ 2 ^ 64 ∧ (s.reg 15).toNat + 24 ≤ 2 ^ 64 := by
  have bounds {j : Nat} {c : Cap} {fields}
      (member : c ∈ σL.entryCaps)
      (cap : c = { guard := .tt, kind := .bytes ⟨⟨0, [(1, j)]⟩, ⟨24, []⟩, .ro, false, fields⟩ }) :
      (BitVec.ofInt 64 (ι j)).toNat + 24 ≤ 2 ^ 64 := by
    have valid : c.valid T ι F s.mem := pre.2.2.1 c member
    rw [cap] at valid
    simp [Cap.valid, Constr.holds, Constr.eval, IExpr.eval] at valid
    rw [BitVec.toNat_ofInt]
    obtain ⟨lo, hi, _⟩ := valid
    rw [Int.emod_eq_of_lt lo (by omega)]
    omega
  have input : s.reg 13 = BitVec.ofInt 64 (ι 3) :=
    word_of_hasInt (pre.1 (13, ⟨0, [(1, 3)]⟩)
      (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have filter : s.reg 15 = BitVec.ofInt 64 (ι 5) :=
    word_of_hasInt (pre.1 (15, ⟨0, [(1, 5)]⟩)
      (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  rw [output_shape pre, input, filter]
  exact ⟨bounds (List.getElem_mem _) outputShapeCap_eq,
    bounds (List.getElem_mem _) Person.Conv.FastPath.CandidatePre.c3_eq,
    bounds (List.getElem_mem _) Person.Conv.FastPath.CandidatePre.c5_eq⟩

/-- The checked prelude preserves all three shape structures read by the
original cell. The original typed frame already excludes these bytes. -/
theorem shape_bytes_outside {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s) (off i : Nat) (fits : off + i < 24) :
    ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem (Person.ConvGuard.oshP s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) ∧
    ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem (s.reg 13 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) ∧
    ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem (s.reg 15 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  have out := output_shape pre
  have stack := pre.2.2.2.2.1
  rw [Person.Conv.FastPath.CandidatePre.stackL] at stack
  have args := FirstCellInputs.argument_bytes_outside pre stack off i
  rw [out]
  exact ⟨stack outputShapeCap (List.getElem_mem _) _ (shapeByte outputShapeCap_eq fits),
    args.2.1 fits, args.2.2 fits⟩

private theorem descriptor_separated {base ptr : Word} {len : Nat}
    (nowrap : ptr.toNat + 24 ≤ 2 ^ 64)
    (outside : ∀ i < 24, ¬ (⟨base, len⟩ : Region).mem (ptr + BitVec.ofNat 64 i))
    (positive : 0 < len) :
    ptr.toNat + 24 ≤ base.toNat ∨ base.toNat + len ≤ ptr.toNat := by
  by_cases below : ptr.toNat < base.toNat
  · left
    apply Nat.le_of_not_gt
    intro overlap
    let i := base.toNat - ptr.toNat
    have small : i < 24 := by omega
    have address : ptr + BitVec.ofNat 64 i = base := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have misses := outside i small
    rw [address] at misses
    apply misses
    change (base - base).toNat < len
    simpa
  · right
    apply Nat.le_of_not_gt
    intro overlap
    have misses := outside 0 (by decide)
    simp only [BitVec.add_zero] at misses
    apply misses
    change (ptr - base).toNat < len
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega

/-- The shape capabilities are on either side of the original frame.
A byte in an overlapping descriptor would contradict the typed frame. -/
theorem shape_separated {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s) :
    let separated := fun ptr : Word =>
      ptr.toNat + 24 ≤ (s.reg 2).toNat - 352 ∨ (s.reg 2).toNat ≤ ptr.toNat
    separated (Person.ConvGuard.oshP s) ∧ separated (s.reg 13) ∧ separated (s.reg 15) := by
  have stack : 352 ≤ (s.reg 2).toNat := pre.2.2.2.2.2
  have stackBase : (s.reg 2 - 352#64).toNat = (s.reg 2).toNat - 352 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr stack)
  have separate {ptr : Word} (nowrap : ptr.toNat + 24 ≤ 2 ^ 64)
      (outside : ∀ i < 24, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem (ptr + BitVec.ofNat 64 i)) :
      ptr.toNat + 24 ≤ (s.reg 2).toNat - 352 ∨ (s.reg 2).toNat ≤ ptr.toNat := by
    have ordered := descriptor_separated (base := s.reg 2 - 352#64) (len := 352)
      nowrap outside (by decide)
    rw [stackBase, show (s.reg 2).toNat - 352 + 352 = (s.reg 2).toNat by omega] at ordered
    exact ordered
  obtain ⟨out, input, filter⟩ := shape_no_wrap pre
  exact ⟨separate out (fun i hi => by simpa using (shape_bytes_outside pre 0 i (by omega)).1),
    separate input (fun i hi => by simpa using (shape_bytes_outside pre 0 i (by omega)).2.1),
    separate filter (fun i hi => by simpa using (shape_bytes_outside pre 0 i (by omega)).2.2)⟩

/-- The writable output capability is separated from every read-only
shape descriptor, independently of their relative addresses. -/
theorem shape_bytes_outside_output {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s) (j : Nat) (fits : j < 24) :
    let output : Region :=
      ⟨Person.ConvGuard.outP s, Person.ConvGuard.H s * Person.ConvGuard.W s * Person.ConvGuard.OD s⟩
    ¬ output.mem (Person.ConvGuard.oshP s + BitVec.ofNat 64 j) ∧
    ¬ output.mem (s.reg 13 + BitVec.ofNat 64 j) ∧
    ¬ output.mem (s.reg 15 + BitVec.ofNat 64 j) := by
  have input : s.reg 13 = BitVec.ofInt 64 (ι 3) :=
    word_of_hasInt (pre.1 (13, ⟨0, [(1, 3)]⟩)
      (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have filter : s.reg 15 = BitVec.ofInt 64 (ι 5) :=
    word_of_hasInt (pre.1 (15, ⟨0, [(1, 5)]⟩)
      (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have atByte {cap : Cap} {base : Nat} {fields}
      (eq : cap = { guard := .tt, kind := .bytes ⟨⟨0, [(1, base)]⟩, ⟨24, []⟩, .ro, false, fields⟩ }) :
      cap.fp ι F (BitVec.ofInt 64 (ι base) + BitVec.ofNat 64 j) := by
    have member := shapeByte (ι := ι) (F := F) eq (off := j) (i := 0) (by omega)
    simpa only [BitVec.add_zero] using member
  dsimp only
  rw [output_shape pre, input, filter]
  exact ⟨OutputCapability.output_separate_from_source pre (i := 9) (by decide) (by decide)
      (atByte outputShapeCap_eq),
    OutputCapability.output_separate_from_source pre (i := 3) (by decide) (by decide)
      (atByte Person.Conv.FastPath.CandidatePre.c3_eq),
    OutputCapability.output_separate_from_source pre (i := 5) (by decide) (by decide)
      (atByte Person.Conv.FastPath.CandidatePre.c5_eq)⟩

/-- The two modular distances give the output/descriptor frame in
both address orders and at the address-space boundary. -/
theorem shape_output_gaps {s : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (pre : σL.Pre T ι F s)
    (positive : 0 < Person.ConvGuard.H s * Person.ConvGuard.W s * Person.ConvGuard.OD s) :
    let out := Person.ConvGuard.outP s
    let count := Person.ConvGuard.H s * Person.ConvGuard.W s * Person.ConvGuard.OD s
    let gaps := fun ptr : Word => 24 ≤ (out - ptr).toNat ∧ count ≤ (ptr - out).toNat
    gaps (Person.ConvGuard.oshP s) ∧ gaps (s.reg 13) ∧ gaps (s.reg 15) := by
  let out := Person.ConvGuard.outP s
  let count := Person.ConvGuard.H s * Person.ConvGuard.W s * Person.ConvGuard.OD s
  have gaps {ptr : Word} (outside : ∀ i < 24, ¬ (⟨out, count⟩ : Region).mem
      (ptr + BitVec.ofNat 64 i)) : 24 ≤ (out - ptr).toNat ∧ count ≤ (ptr - out).toNat := by
    constructor
    · apply Nat.le_of_not_gt
      intro overlap
      have no := outside (out - ptr).toNat overlap
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show ptr + (out - ptr) = out by bv_omega] at no
      apply no
      change (out - out).toNat < count
      simpa
    · apply Nat.le_of_not_gt
      intro overlap
      have no := outside 0 (by decide)
      simp only [BitVec.add_zero] at no
      apply no
      change (ptr - out).toNat < count
      exact overlap
  exact ⟨gaps (fun i hi => (shape_bytes_outside_output pre i hi).1),
    gaps (fun i hi => (shape_bytes_outside_output pre i hi).2.1),
    gaps (fun i hi => (shape_bytes_outside_output pre i hi).2.2)⟩

/-- At a typed guarded original entry the accepted replay reaches the
successful cut with rank zero. Every read used to rule out an alternate
is outside the actual 352-byte prologue frame. -/
theorem typed_guarded_rank_zero {s finish : State} {n : Nat} {ι : Val} {F : TokFp}
    (T : TokEnv)
    (entry : Entry Person.ConvHot.Drc Person.ConvHot.ec s)
    (pre : σL.Pre T ι F s) (guard : Person.ConvGuard.Guard s)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cLc)
      (inDom Person.ConvHot.Drc) n s finish) :
    ∃ u m, ((u.pc = 0x8d69c ∧
        ∀ w : Nat → Word, Person.Generated.Replay.Certificate.replayCert.R.left.rank.eval (Rel.regN u) u.mem w = 0) ∧
      (∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem x → u.mem x = s.mem x) ∧ Person.ConvE2E.KeptL s u ∧
        LeftSharedSlots.Holds s u ∧ LeftGuardReplay.SavedParameters s u ∧
        LeftGuardReplay.InputShapeRegisters s u ∧ LeftGuardReplay.SavedShape s u ∧
        LeftGuardReplay.RemainingPins s u) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cLc)
        (inDom Person.ConvHot.Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cLc)
        (inDom Person.ConvHot.Drc) m u finish ∧ m < n := by
  have output := output_shape pre
  have preSaved := pre
  obtain ⟨regs, _, _, _, stack, _⟩ := pre
  have input := word_of_hasInt (regs (13, ⟨0, [(1, 3)]⟩)
    (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  have filter := word_of_hasInt (regs (15, ⟨0, [(1, 5)]⟩)
    (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide))
  rw [Person.Conv.FastPath.CandidatePre.stackL] at stack
  apply LeftGuardReplay.guarded_rank_zero entry.pc entry.live entry.retAligned guard _ run
  intro base width h i hi
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨k, hk, rfl⟩
  · change ¬ (s.reg 2 + 8 + BitVec.ofNat 64 i - (s.reg 2 - 352)).toNat < 352
    bv_omega
  · rcases h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · rw [output]
      rcases (show k = 4#64 ∨ k = 8#64 ∨ k = 12#64 ∨ k = 16#64 by simpa using hk) with
        rfl | rfl | rfl | rfl
      all_goals exact stack outputShapeCap (List.getElem_mem _) _ (shapeByte outputShapeCap_eq (by omega))
    · change ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem (s.reg 15 + k + BitVec.ofNat 64 i)
      rw [filter]
      rcases (show k = 4#64 ∨ k = 8#64 ∨ k = 12#64 ∨ k = 16#64 by simpa using hk) with
        rfl | rfl | rfl | rfl
      all_goals exact stack _ (List.getElem_mem _) _ (shapeByte Person.Conv.FastPath.CandidatePre.c5_eq (by omega))
    · change ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem (s.reg 13 + k + BitVec.ofNat 64 i)
      rw [input]
      rcases (show k = 4#64 ∨ k = 8#64 ∨ k = 12#64 ∨ k = 16#64 by simpa using hk) with
        rfl | rfl | rfl | rfl
      all_goals exact stack _ (List.getElem_mem _) _ (shapeByte Person.Conv.FastPath.CandidatePre.c3_eq (by omega))
  · have check : LeftGuardReplay.parameterReads.all (fun q => q.1.toNat + q.2 ≤ 48) = true := by decide
    have width : k.toNat + width ≤ 48 := of_decide_eq_true (List.all_eq_true.mp check _ hk)
    have apart := (FirstCellInputs.argument_bytes_outside preSaved stack k.toNat i).1 (by omega)
    change ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem (s.reg 10 + k + BitVec.ofNat 64 i)
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using apart

#print axioms typed_guarded_rank_zero
end Person.Fast.LeftTypedHead
