import NoCompiler.A64.Rel.SoundVecAcross
import NoCompiler.A64.Rel.SoundVecMem

/-!
Moves between general and vector registers: `fmov` of a w, x or the upper half of a vector
register in either direction (`fmovGprVec`).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

theorem laneN_64_0 (V : BitVec 128) : laneN V 64 0 = V.truncate 64 := by
  apply BitVec.eq_of_toNat_eq; simp [laneN, BitVec.toNat_setWidth]

theorem laneN_64_1 (V : BitVec 128) : laneN V 64 1 = V.extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq; simp [laneN, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem laneN_32_0 (V : BitVec 128) : laneN V 32 0 = (V.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [laneN, BitVec.toNat_setWidth]

theorem laneN_zext64 (x : Word) (i : Nat) :
    laneN (x.zeroExtend 128) 64 i = if i = 0 then x else 0 := by
  have hx := x.isLt
  split
  · rename_i h; subst h; apply BitVec.eq_of_toNat_eq; simp [laneN, Nat.mod_eq_of_lt hx]
  · rename_i h
    apply BitVec.eq_of_toNat_eq
    simp only [laneN, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_zero]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp

theorem laneN_zext32 (x : Word) (i : Nat) :
    laneN ((x.truncate 32).zeroExtend 128) 32 i = if i = 0 then BitVec.ofNat 64 (x.toNat % 2 ^ 32) else 0 := by
  have hx : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  split
  · rename_i h; subst h; apply BitVec.eq_of_toNat_eq; simp [laneN, BitVec.toNat_setWidth]
  · rename_i h
    apply BitVec.eq_of_toNat_eq
    simp only [laneN, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_zero]
    rw [Nat.mod_eq_of_lt (show x.toNat % 2 ^ 32 < 2 ^ 128 by omega),
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp

theorem laneN_app64 (hi lo : Word) (i : Nat) (hi2 : i < 2) :
    laneN (hi ++ lo) 64 i = if i = 0 then lo else hi := by
  have := hi.isLt; have := lo.isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [laneN, toNat_app]; simp; omega
  · rw [laneN, toNat_app]; simp
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by assumption)]
    simp; omega

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_fmovGprVec (C : Ctx ld ρ σ s p) (sf : Bool) (ftype rmode : BitVec 2) (opc : BitVec 3)
    (rn rd : BitVec 5) :
    Cov ρ (exec (.fmovGprVec sf ftype rmode opc rn rd) s)
      (step1 ld p (.fmovGprVec sf ftype rmode opc rn rd) σ) := by
  have hv := C.rep.vrep
  simp only [step1]
  split
  · rename_i ho; subst ho
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec false 0#2 0#2 6#3 rn rd) s =
        (s.writeReg64 (Reg.fromZRBits rd) ((s.readVReg32 rn).zeroExtend 64)).advancePC from rfl]
      refine rep_advance (rep_wr64 C.rep _ ?_) (by rw [writeReg64_pc, C.pc])
      rw [rdL_V C rn (by decide) (by decide), laneN_32_0]; rfl
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec true 1#2 0#2 6#3 rn rd) s =
        (s.writeReg64 (Reg.fromZRBits rd) (s.readVReg64 rn)).advancePC from rfl]
      refine rep_advance (rep_wr64 C.rep _ ?_) (by rw [writeReg64_pc, C.pc])
      rw [rdL_V C rn (by decide) (by decide), laneN_64_0]; rfl
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec true 2#2 1#2 6#3 rn rd) s =
        (s.writeReg64 (Reg.fromZRBits rd) ((s.readVReg128 rn).extractLsb' 64 64)).advancePC from rfl]
      refine rep_advance (rep_wr64 C.rep _ ?_) (by rw [writeReg64_pc, C.pc])
      rw [rdL_V C rn (by decide) (by decide), laneN_64_1]
    · trivial
  split
  · rename_i _ ho; subst ho
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec false 0#2 0#2 7#3 rn rd) s =
        (s.writeVReg128 rd (((s.readReg64 (Reg.fromZRBits rn)).truncate 32).zeroExtend 128)).advancePC from rfl]
      apply cov_wrV C rd (by decide)
      intro i _
      rw [laneN_zext32]
      split
      · rw [mskT_W ρ (by decide), rd64_W C.rep]
      · rfl
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec true 1#2 0#2 7#3 rn rd) s =
        (s.writeVReg128 rd ((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128)).advancePC from rfl]
      apply cov_wrV C rd (by decide)
      intro i _
      rw [laneN_zext64]
      split
      · rw [rd64_W C.rep]
      · rfl
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show exec (.fmovGprVec true 2#2 1#2 7#3 rn rd) s =
        (s.writeVReg128 rd (s.readReg64 (Reg.fromZRBits rn) ++ (s.readVReg128 rd).truncate 64)).advancePC from rfl]
      apply cov_wrV C rd (by decide)
      intro i hi
      have hi2 : i < 2 := hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [laneN_app64 _ _ 0 (by decide)]; simp only [if_true]
        rw [rdL_V C rd (by decide) (by decide), laneN_64_0]
      · rw [laneN_app64 _ _ 1 (by decide)]; simp only [Nat.one_ne_zero, if_false, if_true]
        rw [rd64_W C.rep]
    · trivial
  · trivial

end

end NoCompiler.A64.Rel
