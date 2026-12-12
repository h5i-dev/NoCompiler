import Person.Conv.FastPath.Left.PairCell
import Person.Conv.FastPath.Left.Pins
import Person.Conv.FastPath.Reorder.Links

/-! Certify the scalar inner loop's input and filter pointers at the actual left cuts. -/

namespace Person.Fast.PairCellLeft
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvNest

private def dim (k off : Nat) : Tm :=
  .ld .lw (.mvar 1) (.rop .add (.var k) (.lit (BitVec.ofNat 64 off)))

private def beforeInput : Tm :=
  .rop .add (.rop .add (.var 14) (.rwop .mulw (.rwop .divw (.var 35) (.var 30)) (.var 31)))
    (.rwop .mulw (dim 37 16)
      (.rop .add (.var 34) (.rwop .mulw (dim 37 12)
        (.rop .add (.var 33) (.rwop .mulw (.var 32) (dim 37 8))))))

private def beforeFilter : Tm :=
  .rop .add (.var 16) (.rop .mul (.rop .mul (dim 36 12) (dim 36 16))
    (.rwop .mulw (dim 36 8) (.var 35)))

private def afterInput : Tm :=
  .rop .add (.var 14) (.rop .mul
    (.rop .add (.rop .mul (.var 33) (.var 4)) (.var 34)) (.var 31))

private def afterFilter : Tm :=
  .rop .add (.var 16) (.rop .mul (.var 35) (.var 31))

private theorem dim_eq {ρ : Env} (head : P0L.Holds ρ) {k off : Nat} {t : Tm}
    (member : (Tm.br .beq (dim k off) t) ∈ SL.C.facts) :
    (dim k off).W ρ = t.W ρ := by
  have fact := fact_of head member
  simpa only [Tm.B_br, evalBr, beq_iff_eq] using fact

private theorem input_eq {ρ : Env} (head : P0L.Holds ρ) :
    beforeInput.W ρ = afterInput.W ρ := by
  have h := headW head
  have dimH := dim_eq head (show Tm.br .beq (dim 37 8) (.var 3) ∈ SL.C.facts by native_decide)
  have dimW := dim_eq head (show Tm.br .beq (dim 37 12) (.var 4) ∈ SL.C.facts by native_decide)
  have dimD := dim_eq head (show Tm.br .beq (dim 37 16) (.var 31) ∈ SL.C.facts by native_decide)
  simp only [beforeInput, afterInput, Tm.W_rop, Tm.W_rwop, Tm.W_var, evalR]
  rw [dimH, dimW, dimD]
  simp only [Tm.W_var]
  rw [Person.Conv.FastPath.Reorder.Links.addr_in _ _ _ _ _ _ _ _ _ h.b0
    (BitVec.lt_def.mp h.y) (BitVec.le_def.mp h.H) (BitVec.lt_def.mp h.x)
    (BitVec.le_def.mp h.W) (BitVec.lt_def.mp h.oc) (BitVec.le_def.mp h.OD)
    (BitVec.le_def.mp h.D), BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_mul]
  simp

private theorem filter_eq {ρ : Env} (head : P0L.Holds ρ) :
    beforeFilter.W ρ = afterFilter.W ρ := by
  have h := headW head
  have dimH := dim_eq head (show Tm.br .beq (dim 36 8) (.lit 1) ∈ SL.C.facts by native_decide)
  have dimW := dim_eq head (show Tm.br .beq (dim 36 12) (.lit 1) ∈ SL.C.facts by native_decide)
  have dimD := dim_eq head (show Tm.br .beq (dim 36 16) (.var 31) ∈ SL.C.facts by native_decide)
  simp only [beforeFilter, afterFilter, Tm.W_rop, Tm.W_rwop, Tm.W_var, evalR]
  rw [dimH, dimW, dimD]
  simp only [Tm.W_var, Tm.W_lit]
  have hoc := BitVec.lt_def.mp h.oc
  have hod : (ρ.w 30).toNat ≤ 256 := BitVec.le_def.mp h.OD
  change ρ.w 16 + 1#64 * ρ.w 31 * evalRW .mulw 1#64 (ρ.w 35) = _
  rw [Person.Conv.FastPath.Reorder.Links.addr_flt _ _ _ (by omega), BitVec.mul_comm (ρ.w 31) (ρ.w 35)]

private def addressRows : List (Path × Tm × Bool) :=
  [(P0L, norm (eqT beforeInput afterInput), true),
    (P0L, norm (eqT beforeFilter afterFilter), true)]

private theorem addressRows_sound : TabOk addressRows := by
  intro row member ρ holds
  simp only [addressRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · rw [norm_B, eqT_B, input_eq holds]
    simp
  · rw [norm_B, eqT_B, filter_eq holds]
    simp

abbrev pinDec := decTabSub addressRows checkedSegmentDec

theorem pinDec_sound : DecSound pinDec :=
  decTabSub_sound addressRows_sound checkedSegmentDec_sound

open Person.Conv.FastPath.Left.Check (certSpec)
open Person.Generated.Replay.Left (replayCode)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def pinsOk : Bool :=
  (certSpec.endsJ NoCompiler.ISA.RV64.Rel.Lowered.isa checkedSegmentDec replayCode Person.ConvHot.Drc).all fun e =>
    e.2.2.length == 1 && e.2.2.all fun r => match r.1 with
      | .sum J => J.pinOk pinDec r.2.2 e.2.1 tgL && J.memOk r.2.2 2384 1 && r.2.1 == 0 &&
          J.g == gL && J.N == .var 36 && J.k == 32 && J.a == 33 && J.w32
      | .map _ => false

theorem pins_checked : pinsOk = true := by native_decide

end Person.Fast.PairCellLeft
