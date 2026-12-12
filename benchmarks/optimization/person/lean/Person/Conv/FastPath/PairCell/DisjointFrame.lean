import Person.Conv.FastPath.Right.DisjointVisit
import Person.Conv.FastPath.Prelude.OutputCapability
open NoCompiler.ISA.RV64

/-! Frame the operand bytes from the typed entry layout and the actual
output-cell addresses at any visited cut. -/
namespace Person.Conv.FastPath.PairCell.DisjointFrame
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.ConvNest
open Person.Conv.FastPath.CandidatePre (σL)
open Person.Conv.FastPath.Prelude.FirstCellLayout (cut coordinates_of_cut)

/-- A byte from any of the input capabilities misses the actual lane
stores and the scratch window, regardless of allocation order. -/
theorem typed_read_misses_stores {s : State} {ρ : Env} {T : Typed.TokEnv}
    {ι : Logic.Val} {F : Typed.TokFp} {i : Nat} {x : Word}
    (pre : σL.Pre T ι F s)
    (layout : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (facts : ∀ f ∈ cut.facts, f.B ρ = true)
    (output : ρ.w 29 = Person.ConvGuard.outP s) (stack : ρ.w 2 = s.reg 2 - 2384#64)
    (count : (lT.W ρ).toNat = Person.ConvGuard.H s * Person.ConvGuard.W s * Person.ConvGuard.OD s)
    (cap : i < σL.entryCaps.length) (different : i ≠ 10)
    (read : (σL.entryCaps[i]'cap).fp ι F x) :
    ¬ (zoneR (ρ.w 2) 0 136).mem x ∧ ∀ c ∈ [c0R, c1R], c.W ρ ≠ x := by
  refine ⟨?_, ?_⟩
  · intro scratch
    apply layout _ (List.getElem_mem cap) x read
    change (x - (s.reg 2 - 2384#64)).toNat < 2384
    rw [← stack]
    change (x - (ρ.w 2 - 0#64)).toNat < 136 at scratch
    rw [BitVec.sub_zero] at scratch
    omega
  · intro c member equal
    have cell := Person.Conv.FastPath.Right.DisjointVisit.cells_in_output (coordinates_of_cut facts) c member
    rw [equal, oT_eq, count] at cell
    change (⟨ρ.w 29, _⟩ : Region).mem x at cell
    rw [output] at cell
    exact Person.Conv.FastPath.Prelude.OutputCapability.output_separate_from_source pre cap different read cell

/-- Lift the byte-frame result to an operand read of any machine load
width. The caller identifies the load's bytes in the typed capability. -/
theorem typed_load_of_cell_frame {s : State} {ρ : Env} {T : Typed.TokEnv}
    {ι : Logic.Val} {F : Typed.TokFp} {i : Nat} {addr : Word} {op : LdOp}
    {after before : Word → Byte}
    (pre : σL.Pre T ι F s)
    (layout : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (facts : ∀ f ∈ cut.facts, f.B ρ = true)
    (output : ρ.w 29 = Person.ConvGuard.outP s) (stack : ρ.w 2 = s.reg 2 - 2384#64)
    (count : (lT.W ρ).toNat = Person.ConvGuard.H s * Person.ConvGuard.W s * Person.ConvGuard.OD s)
    (cap : i < σL.entryCaps.length) (different : i ≠ 10)
    (read : ∀ byte < op.width, (σL.entryCaps[i]'cap).fp ι F (addr + BitVec.ofNat 64 byte))
    (frame : ∀ x, ¬ (zoneR (ρ.w 2) 0 136).mem x →
      (∀ c ∈ [c0R, c1R], c.W ρ ≠ x) → after x = before x) :
    loadVal op after addr = loadVal op before addr := by
  apply NoCompiler.Rel.loadVal_congr op
  apply Machine.readLE_congr
  intro byte hbyte
  obtain ⟨scratch, stores⟩ :=
    typed_read_misses_stores pre layout facts output stack count cap different (read byte hbyte)
  exact frame _ scratch stores

/-- The symbolic stack simplifier preserves a byte outside its checked
stack region. The byte may lie above or below the region. -/
theorem stackSt_mem_of_disjoint {ρ : Env} {m : Tm} {size base : Nat} {x : Word}
    (stores : stackSt size m = some base)
    (spBound : (ρ.w 2).toNat + size < 2 ^ 64)
    (outside : ¬ (⟨ρ.w 2, size⟩ : Region).mem x) :
    m.M ρ x = ρ.m base x := by
  apply stackSt_M_outside (ρ := ρ) _ spBound stores
  by_cases less : x.toNat < (ρ.w 2).toNat
  · exact .inl less
  · right
    change ¬ (x - ρ.w 2).toNat < size at outside
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_gt less))] at outside
    omega

#print axioms stackSt_mem_of_disjoint
#print axioms typed_load_of_cell_frame
#print axioms typed_read_misses_stores
end Person.Conv.FastPath.PairCell.DisjointFrame
