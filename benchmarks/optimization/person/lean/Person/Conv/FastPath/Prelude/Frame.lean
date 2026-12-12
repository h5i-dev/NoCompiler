import Person.Conv.FastPath.CandidatePre
import Person.Conv.Guard.Spec
open NoCompiler.ISA.RV64

/-! Transport of the entry shift array across the candidate's prelude. -/
namespace Person.Conv.FastPath.Prelude.Frame
open NoCompiler NoCompiler.Typed NoCompiler.ISA.RV64.Typed NoCompiler.Rel NoCompiler.Machine NoCompiler.Logic
open Person.Conv.FastPath.CandidatePre (σL)

private def shiftCap : Cap := σL.entryCaps[2]'(by decide)
private theorem shiftCap_mem : shiftCap ∈ σL.entryCaps := List.getElem_mem _

private theorem shiftCap_eq : shiftCap =
    { kind := .bytes {
        base := ⟨0, [(1, 2)]⟩
        len := ⟨0, [(4, 14)]⟩
        mode := .ro
        heap := false
        fields := [] } } := by decide

private theorem shift_byte (T : TokEnv) {ι : Val} {F : TokFp} {s : State}
    (pre : σL.Pre T ι F s) (guard : Person.ConvGuard.Guard s)
    {i j : Nat} (hi : i < Person.ConvGuard.OD s) (hj : j < 4) :
    shiftCap.fp ι F (regN s 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
  have positive := (Person.Conv.FastPath.CandidatePre.guard_iota T pre guard).2.2.2
  obtain ⟨regs, _, valid, _, _, _⟩ := pre
  have h12 := regs (12, ⟨0, [(1, 2)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  simp [HasInt, IExpr.eval] at h12
  have base : regN s 12 = BitVec.ofInt 64 (ι 2) := by
    change ((s.reg 12).toNat : Int) % _ = _ at h12
    apply BitVec.eq_of_toNat_eq
    change (s.reg 12).toNat = _
    rw [BitVec.toNat_ofInt]
    have bound := (s.reg 12).isLt
    omega
  have h5 := valid _ (List.getElem_mem (show 5 < σL.entryCaps.length by decide))
  rw [Person.Conv.FastPath.CandidatePre.c5_eq] at h5
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at h5
  have r15 := regs (15, ⟨0, [(1, 5)]⟩) (by rw [Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  simp [HasInt, IExpr.eval] at r15
  obtain ⟨b0, b24, ⟨_, hlo, hhi, hf⟩, _⟩ := h5
  have od : (Person.ConvGuard.OD s : Int) = ι 14 :=
    Person.Conv.FastPath.CandidatePre.field32 (r := 15) (by decide) r15 b0 b24 (by decide) hf (by omega) hhi
  obtain ⟨_, _, _, _, _, _, _, _, small, _⟩ := (Person.ConvGuard.spec_of_guard s guard).bounds
  have offLt : 4 * i + j < 2 ^ 64 := by omega
  have len : (4 * ι 14).toNat = 4 * Person.ConvGuard.OD s := by rw [← od]; omega
  rw [shiftCap_eq]
  simp only [Cap.fp, Cap.regions, BytesCap.region, Constr.eval, ite_true, List.mem_singleton, exists_eq_left]
  simp only [IExpr.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.one_mul, Int.add_zero, Int.zero_add]
  rw [← base, len]
  change (regN s 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j - regN s 12).toNat <
    4 * Person.ConvGuard.OD s
  rw [show regN s 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j - regN s 12 =
      BitVec.ofNat 64 (4 * i + j) by rw [BitVec.ofNat_add, BitVec.add_assoc]; bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt offLt]
  omega

/-- The typed layout and permissions carry valid shifts from the original entry
to the right head whenever the prelude frames bytes outside its stack space. -/
theorem shifts_at_head (T : TokEnv) {ι : Val} {F : TokFp} {l s v : State}
    {Z : Word → Prop}
    (pre : σL.Pre T ι F l) (guard : Person.ConvGuard.Guard l)
    (data : Person.ConvGuard.ShiftData l.mem (regN l 12) (Person.ConvGuard.OD l))
    (readable : ∀ x, ((σL.spec T).perm (ι, F) l).readable x → ¬ Z x)
    (layout : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l 2384).mem x)
    (same : ∀ x, ¬ Z x → s.mem x = l.mem x)
    (frame : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l 2384).mem x → v.mem x = s.mem x) :
    ∀ i, i < Person.ConvGuard.OD l →
      let shift := loadVal .lw v.mem (regN l 12 + BitVec.ofNat 64 (4 * i))
      (-31 : Int) ≤ shift.toInt ∧ shift.toInt ≤ 31 := by
  apply data.load_after_frame
  intro i hi j hj
  have byte := shift_byte T pre guard hi hj
  exact (frame _ (layout _ shiftCap_mem _ byte)).trans
    (same _ (readable _ (Person.Conv.FastPath.CandidatePre.fp_readable σL T shiftCap_mem byte)))

end Person.Conv.FastPath.Prelude.Frame
