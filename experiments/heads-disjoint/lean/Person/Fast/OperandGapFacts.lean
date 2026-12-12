import Person.Fast.FirstCellEnv
import Person.Fast.FirstCellInputs
import Person.Fast.OperandRanges
open NoCompiler.ISA.RV64

/-! Pure facts for the array spans of the repeated cell. -/
namespace Person.Fast.OperandGapFacts
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.ConvNest (lT oT lT_eq oT_eq)
open Person.ConvGuard (H W D OD outP)
open FirstCellInputs (blockWords)

/-- The operands whose old cut facts use a one-sided address ordering. -/
def sources : List (Nat × Nat × Tm) :=
  [(4, 14, .rop .mul (.rop .mul (.var 3) (.var 4)) (.var 31)),
   (6, 16, .rop .mul (.var 30) (.var 31)),
   (1, 11, .rop .mul (.lit 4) (.var 30)),
   (2, 12, .rop .mul (.lit 4) (.var 30)),
   (8, 17, .rop .mul (.lit 4) (.var 30))]

def facts : List Tm := sources.flatMap fun (_, base, size) =>
  [NLemma.leT size (.rop .sub oT (.var base)),
   NLemma.leT lT (.rop .sub (.var base) oT)]

theorem stable {a b : Env} (fixed : ∀ i, i < 32 → a.w i = b.w i)
    (start : ∀ f ∈ facts, f.B a = true) :
    ∀ f ∈ facts, f.B b = true := by
  have pure : facts.all (Tm.pure 32) = true := by decide +kernel
  intro f member
  unfold Tm.B
  rw [← pure_eval fixed f (List.all_eq_true.mp pure f member)]
  exact start f member

/-- The typed contract supplies the symbolic gap facts for every source
array at the actual rank-zero block valuation. -/
theorem of_entry {s v : State} {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s) (guard : Person.ConvGuard.Guard s) :
    ∀ f ∈ facts, f.B (FirstCellEnv.headEnv (blockWords s) v) = true := by
  let ρ := FirstCellEnv.headEnv (blockWords s) v
  have out : oT.W ρ = outP s := by rw [oT_eq]; rfl
  have len : (lT.W ρ).toNat = H s * W s * OD s := by
    rw [lT_eq]
    exact FirstCellInputs.count guard
  obtain ⟨_, h, _, w, _, d, _, _, od, _⟩ := (Person.ConvGuard.spec_of_guard s guard).bounds
  have hw := Nat.mul_le_mul h w
  have hwd := Nat.mul_le_mul hw d
  have odd := Nat.mul_le_mul od d
  have lengths (i k : Nat) (size : Tm) (m : (i, k, size) ∈ sources) :
      i ∈ OperandRanges.arrays ∧ ρ.w k = OperandRanges.address s i ∧
        (size.W ρ).toNat = OperandRanges.width s i := by
    simp only [sources, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
    rcases m with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals refine ⟨by decide, rfl, ?_⟩
    · change (BitVec.ofNat 64 (H s) * BitVec.ofNat 64 (W s) * BitVec.ofNat 64 (D s)).toNat = _
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    · change (BitVec.ofNat 64 (OD s) * BitVec.ofNat 64 (D s)).toNat = _
      rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    all_goals
      change (BitVec.ofNat 64 4 * BitVec.ofNat 64 (OD s)).toNat = _
      rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
  intro f hf
  obtain ⟨⟨i, k, size⟩, member, h⟩ := List.mem_flatMap.mp hf
  obtain ⟨array, addr, sizeEq⟩ := lengths i k size member
  obtain ⟨go, gi⟩ := OperandRanges.disjoint_gaps pre guard array
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [NLemma.leT_B, Tm.W_rop, Tm.W_var, evalR, out, addr, sizeEq]
    exact decide_eq_true go
  · rw [NLemma.leT_B, Tm.W_rop, Tm.W_var, evalR, out, addr, len]
    exact decide_eq_true gi

#print axioms of_entry

/-- A byte in any of the typed operand spans misses the output. This
uses both modular gaps and applies on either side of the stack. -/
theorem outside_output {ρ : Env} (cut : ∀ f ∈ facts, f.B ρ = true)
    {i k : Nat} {size : Tm} (source : (i, k, size) ∈ sources)
    {x : Word} (inside : (x - ρ.w k).toNat < (size.W ρ).toNat) :
    ¬ (⟨oT.W ρ, (lT.W ρ).toNat⟩ : Region).mem x := by
  have before := cut (NLemma.leT size (.rop .sub oT (.var k))) (List.mem_flatMap.mpr ⟨(i, k, size), source, by simp⟩)
  have after := cut (NLemma.leT lT (.rop .sub (.var k) oT)) (List.mem_flatMap.mpr ⟨(i, k, size), source,
    List.mem_cons_of_mem _ List.mem_cons_self⟩)
  rw [NLemma.leT_B, Tm.W_rop, Tm.W_var, evalR] at before after
  exact Nat.not_lt_of_ge (Person.Conv.Arithmetic.OutputGaps.outside_of_region_gaps
    (of_decide_eq_true after) (of_decide_eq_true before) inside)

end Person.Fast.OperandGapFacts
