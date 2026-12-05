import NoCompiler.A64.Rel.SoundFp

/-!
`crc32{c}` as an uninterpreted function (`crcT`, Exec.lean): the term's value is upstream's
`evalCrc32` of the operands (`fpU`'s tag 9).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

theorem crcSzOf_idx (sz : MemWidth) : crcSzOf (crcSzIdx sz) = sz := by cases sz <;> rfl

theorem crcT_W {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}
    (C : Ctx ld ρ σ s p) (c : Bool) (sz : MemWidth) (a b : Tm) :
    (crcT c sz a b).W ρ = (evalCrc32 c sz ((a.W ρ).truncate 32) (b.W ρ)).zeroExtend 64 := by
  unfold crcT
  rw [uf_W C]
  have hk : crcK c sz % 16 = 9 := by unfold crcK; exact fpK_tag (by decide) _ _
  have hf : crcK c sz / 32 = (if c then 1 else 0) + 2 * crcSzIdx sz := by
    unfold crcK; exact fpK_f 9 (by decide) _ _
  simp only [fpU, hk, hf]
  have h1 : (((if c then 1 else 0) + 2 * crcSzIdx sz) % 2 == 1) = c := by cases c <;> simp <;> omega
  have h2 : ((if c then 1 else 0) + 2 * crcSzIdx sz) / 2 = crcSzIdx sz := by cases c <;> simp <;> omega
  rw [h1, h2, crcSzOf_idx]

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_crc32 (C : Ctx ld ρ σ s p) (c : Bool) (sz : MemWidth) (rd rn rm : Arm64.Reg) :
    Cov ρ (exec (.crc32 c sz rd rn rm) s) (step1 ld p (.crc32 c sz rd rn rm) σ) := by
  have e : exec (.crc32 c sz rd rn rm) s =
      (s.writeReg .W32 rd ((evalCrc32 c sz (s.readReg32 rn) (s.readReg64 rm)).zeroExtend 64)).advancePC := by
    simp only [A64.exec, execInstWithSvc, State.writeReg, State.writeReg32]
    congr 2
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth]
  rw [e]
  refine rep_wr1 C.rep C.pc .W32 rd ?_
  show (_ : Word).setWidth 32 = _
  rw [crcT_W C, rd64_W C.rep, rd64_W C.rep]
  rfl

end

end NoCompiler.A64.Rel
