import Person.Conv.FastPath.CandidatePre
open NoCompiler.ISA.RV64

/-! # The filter's side of the stack window, from the typed contract

The candidate's pack map (`DataR`, `maps[0]`) assumes the first `2 * D` filter bytes lie wholly
below the body's stack pointer or wholly above the 2384-byte window it opens with the patch
(`Sp + 2384 <=u F`), without wrapping. Both follow from conv's typed precondition: the filter
capability (`a6`, `OD * D` bytes, `2 ≤ OD` under the guard) is valid (no wrap) and lies outside
conv's 2384-byte stack window. No placement order is assumed. -/

namespace Person.Fast.FilterClear
open NoCompiler NoCompiler.Typed
open Person.Conv.FastPath.CandidatePre (σL σB)

/-- At the body entry `b`: the filter's first `2 * D` bytes miss the stack window
    `[b.sp - 2288, b.sp + 96)` and do not wrap. -/
def FilterClear (b : State) : Prop :=
  (b.reg 16 + 2 * loadVal .lw b.mem (b.reg 13 + 16) ≤ b.reg 2 - 2288 ∨
      b.reg 2 - 2288 + 2384 ≤ b.reg 16) ∧
    b.reg 16 ≤ b.reg 16 + 2 * loadVal .lw b.mem (b.reg 13 + 16) - 1

theorem c6_eq : σL.entryCaps[6]'(by decide) = { guard := .tt, kind := .bytes { base := ⟨0, [(1, 6)]⟩, len := ⟨0, [(1, 17)]⟩, mode := .ro, heap := false, fields := [] } } := by
  native_decide

private theorem fp6 {ι : Val} {F : TokFp} {x : Word}
    (hx : (x - BitVec.ofInt 64 (ι 6)).toNat < (ι 17).toNat) :
    (σL.entryCaps[6]'(by decide)).fp ι F x := by
  rw [c6_eq]
  simp only [Cap.fp, Cap.regions, BytesCap.region, Constr.eval, ite_true, List.mem_singleton,
    exists_eq_left, IExpr.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.one_mul, Int.add_zero, Int.zero_add]
  exact hx

/-- conv's precondition at `l` (with the guard, the caps outside its 2384-byte window) and the
    body's at `b`, 96 bytes lower, give `FilterClear b`. -/
theorem filter_clear {T : TokEnv} {ι ιB : Val} {F : TokFp} {l b : State}
    (preL : σL.Pre T ι F l) (guard : Person.ConvGuard.Guard l)
    (layout : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l 2384).mem x)
    (stackLo : 2384 ≤ (l.reg 2).toNat) (stackHi : (l.reg 2).toNat ≤ 0x1000000000000000)
    (preB : σB.Pre T ιB F b) (same : ∀ x, x ≠ 7 → ιB x = ι x)
    (sp : b.reg 2 = l.reg 2 - 96) :
    FilterClear b := by
  have e6 := same 6 (by decide)
  have e13 := same 13 (by decide)
  have e17 := same 17 (by decide)
  obtain ⟨d8, -, -, od2⟩ := Person.Conv.FastPath.CandidatePre.guard_iota T preL guard
  have constraints := preL.2.1
  simp [σL, Person.Conv.FinalImage.σL, Export.conv_orig_rq_typed.sig_conv_orig, Constr.holds,
    Constr.eval, IExpr.eval] at constraints
  obtain ⟨-, -, -, -, -, -, -, _, _, _, _, _, _, nf, _, _⟩ := constraints
  have m := Int.mul_le_mul_of_nonneg_right od2 (show (0 : Int) ≤ ι 13 by omega)
  have prod : 2 * ι 13 ≤ ι 17 := by
    first
      | (rw [nf]; exact m)
      | (rw [← nf]; exact m)
      | (rw [nf, Int.mul_comm (ι 13)]; exact m)
      | (rw [← nf, Int.mul_comm (ι 13)]; exact m)
  obtain ⟨regs, -, valid, -⟩ := preB
  have v6 := valid _ (show σL.entryCaps[6]'(by decide) ∈ σB.entryCaps by
    rw [Person.Conv.FastPath.CandidatePre.caps_eq]; exact List.getElem_mem _)
  rw [c6_eq] at v6
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at v6
  have v3 := valid _ (show σL.entryCaps[3]'(by decide) ∈ σB.entryCaps by
    rw [Person.Conv.FastPath.CandidatePre.caps_eq]; exact List.getElem_mem _)
  rw [Person.Conv.FastPath.CandidatePre.c3_eq] at v3
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at v3
  obtain ⟨a0, a24, -, -, -, -, hlo13, hhi13, hf13⟩ := v3
  have r13 := regs (13, ⟨0, [(1, 3)]⟩)
    (by rw [Person.Conv.FastPath.CandidatePre.regs_eq, Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  have r16 := regs (16, ⟨0, [(1, 6)]⟩)
    (by rw [Person.Conv.FastPath.CandidatePre.regs_eq, Person.Conv.FastPath.CandidatePre.inRegs_eq]; decide)
  simp [HasInt, IExpr.eval] at r13 r16
  have eD : ((Person.ConvGuard.r32 b.mem (b.reg 13 + 16)).toNat : Int) = ιB 13 :=
    Person.Conv.FastPath.CandidatePre.field32 (r := 13) (by decide) r13 a0 a24 (by decide) hf13 (by omega) hhi13
  have depth : ((loadVal .lw b.mem (b.reg 13 + 16)).toNat : Int) = ι 13 := by
    rw [Person.ConvGuard.lw_eq]
    have msb : (Person.ConvGuard.r32 b.mem (b.reg 13 + 16)).msb = false :=
      BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false msb, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := (Person.ConvGuard.r32 b.mem (b.reg 13 + 16)).isLt; omega)]
    exact eD.trans e13
  have base : ((b.reg 16).toNat : Int) = ι 6 := by
    have := (b.reg 16).isLt
    omega
  have baseW : BitVec.ofInt 64 (ι 6) = b.reg 16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    omega
  have miss (x : Word) (inFilter : (x - b.reg 16).toNat < (ι 17).toNat)
      (inWindow : (x - (l.reg 2 - 2384)).toNat < 2384) : False := by
    refine layout _ (List.getElem_mem (show 6 < σL.entryCaps.length by decide)) x
      (fp6 (by rw [baseW]; exact inFilter)) ?_
    change (x - (l.reg 2 - BitVec.ofNat 64 2384)).toNat < 2384
    exact inWindow
  unfold FilterClear
  generalize hn : loadVal .lw b.mem (b.reg 13 + 16) = n at depth ⊢
  rw [sp]
  refine ⟨?_, by bv_omega⟩
  by_cases below : (b.reg 16).toNat + 2 * n.toNat ≤ (l.reg 2).toNat - 2384
  · left
    bv_omega
  by_cases above : (l.reg 2).toNat ≤ (b.reg 16).toNat
  · right
    bv_omega
  exfalso
  by_cases start : (b.reg 16).toNat ≤ (l.reg 2).toNat - 2384
  · exact miss (l.reg 2 - 2384) (by bv_omega) (by bv_omega)
  · exact miss (b.reg 16) (by bv_omega) (by bv_omega)

#print axioms filter_clear

end Person.Fast.FilterClear
