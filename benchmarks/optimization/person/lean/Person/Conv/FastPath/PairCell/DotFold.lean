import Person.Conv.FastPath.Right.Check
import Person.Conv.FastPath.Folds
import Person.Conv.FastPath.Left.Accumulator

/-! Interpret the actual candidate sum certificate with the existing packed-fold theorem. -/

namespace Person.Conv.FastPath.PairCell.DotFold
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.Conv.FastPath.Compare

private abbrev dot := Person.Conv.FastPath.Right.Check.certSpec.jumps[0]
private def inAddr (i : Nat) : Tm :=
  let a := Tm.rop .add (.var 34) (.rop .mul (.lit 8) (.var 32))
  if i = 0 then a else .rop .add a (.lit (BitVec.ofNat 64 i))
private def item (i : Nat) : Tm :=
  .rop .mul
    (.ld .ld (.mvar 1) (.rop .add (.rop .add (.var 35) (.lit (BitVec.ofNat 64 (136 + 8 * i))))
      (.rop .mul (.lit 64) (.var 32))))
    (.rop .add (.ld .lb (.mvar 1) (inAddr i)) (.lit 128))
private def block : Nat → Tm
  | 0 => item 0
  | n+1 => .rop .add (block n) (item (n+1))
private theorem g_eq : dot.g = block 7 := by native_decide
private theorem block_eval (ρ : Env) (n : Nat) :
    (block n).W ρ = bsum (n+1) (fun i => (item i).W ρ) := by
  induction n with
  | zero => simp [block, bsum]
  | succ n ih =>
    change (block n).W ρ + (item (n+1)).W ρ = _
    rw [ih]
    rfl
private theorem chunk_eq {J : SumSpec} (g : J.g = dot.g) (counterVar : J.k = 32)
    (ρ : Env) (k : Nat) :
    J.G ρ (BitVec.ofNat 64 k) =
      bsum 8 (fun i =>
        loadVal .ld (ρ.m 1) (ρ.w 35 + BitVec.ofNat 64 (136 + 8 * (8 * k + i))) *
        ((ρ.m 1 (ρ.w 34 + BitVec.ofNat 64 (8 * k + i))).signExtend 64 + 128#64)) := by
  unfold SumSpec.G
  rw [g, g_eq, block_eval]
  apply Person.Conv.FastPath.Folds.bsum_congr
  intro i _
  have scaled (x : Word) : 8#64 * (8#64 * x) = 64#64 * x := by
    rw [← BitVec.mul_assoc]
    rfl
  by_cases hi : i = 0 <;> simp only [item, inAddr, hi, counterVar, Tm.W_rop, Tm.W_ld, Tm.M_mvar, Tm.W_var, Tm.W_lit,
    evalR, Person.ConvNest.lb_val, ite_true, ite_false, Nat.reduceEqDiff] <;>
    simp only [Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_mul] <;>
    simp only [scaled] <;>
    congr 2 <;> ac_rfl
/-- Connect the recorded sum jump to the packed accumulator once its input words
and starting values have been identified. -/
theorem dot_fact {J : SumSpec} {ρ : Env} {head : Rel.Side} {n : Nat} {f0 f1 x : Nat → Int}
    (g : J.g = dot.g) (counterVar : J.k = 32) (accumulatorVar : J.a = 33) (wide : J.w32 = false)
    (fact : J.Fact 0 head ρ)
    (counter : (J.bEnv head ρ).w 32 = 0)
    (accumulator : (J.bEnv head ρ).w 33 = 0)
    (count : (J.N.W (J.bEnv head ρ)).toNat = n)
    (weights : ∀ k < n, ∀ i < 8,
      loadVal .ld ((J.bEnv head ρ).m 1)
        ((J.bEnv head ρ).w 35 + BitVec.ofNat 64 (136 + 8 * (8 * k + i))) =
          BitVec.ofInt 64 (f1 (8 * k + i) * 2 ^ 24 + f0 (8 * k + i)))
    (input : ∀ k < n, ∀ i < 8,
      x (8 * k + i) = (((J.bEnv head ρ).m 1)
        ((J.bEnv head ρ).w 34 + BitVec.ofNat 64 (8 * k + i))).toInt + 128) :
    ρ.w (fb 0) = accR n f0 f1 x := by
  rw [show ρ.w (fb 0) = J.rhs head ρ from fact]
  simp only [SumSpec.rhs]
  rw [counterVar, accumulatorVar, counter, accumulator, count]
  have zero (i : Nat) : (0 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 i := BitVec.zero_add _
  have add : J.op = (· + ·) := by
    funext a b
    unfold SumSpec.op
    rw [wide]
    rfl
  rw [add]
  simp only [zero, chunk_eq g counterVar]
  change wfold (· + ·) 0 _ n = _
  exact Person.Conv.FastPath.Folds.accR_fold _ _ n f0 f1 x weights input

/-- The dot jump's setup stores are confined to the scratch prefix. Reuse the
head buffer above it and the head input bytes below the stack. -/
theorem dot_fact_of_buffer {J : SumSpec} {ρ : Env} {head : Rel.Side} {n : Nat}
    {f0 f1 : Nat → Int} (g : J.g = dot.g) (counterVar : J.k = 32)
    (accumulatorVar : J.a = 33) (wide : J.w32 = false)
    (fact : J.Fact 0 head ρ)
    (counter : (J.bEnv head ρ).w 32 = 0) (accumulator : (J.bEnv head ρ).w 33 = 0)
    (count : (J.N.W (J.bEnv head ρ)).toNat = n)
    (bufferBase : (J.bEnv head ρ).w 35 = ρ.w 2)
    (stores : J.memOk head 136 1 = true)
    (stackBound : (ρ.w 2).toNat < 2 ^ 60) (depth : n ≤ 32)
    (buffer : ∀ i < 8 * n,
      loadVal .ld (ρ.m 1) (ρ.w 2 + BitVec.ofNat 64 (136 + 8 * i)) =
        BitVec.ofInt 64 (f1 i * 2 ^ 24 + f0 i))
    (inputBelow : ∀ i < 8 * n,
      ((J.bEnv head ρ).w 34 + BitVec.ofNat 64 i).toNat < (ρ.w 2).toNat) :
    ρ.w (fb 0) = accR n f0 f1
      (fun i => ((ρ.m 1) ((J.bEnv head ρ).w 34 + BitVec.ofNat 64 i)).toInt + 128) := by
  refine dot_fact g counterVar accumulatorVar wide fact counter accumulator count ?_ ?_
  · intro k hk i hi
    rw [bufferBase, ← buffer (8 * k + i) (by omega)]
    apply NoCompiler.Rel.loadVal_congr .ld
    apply Machine.readLE_congr
    intro j hj
    apply SumSpec.memOk_m_outside stores (Or.inr ?_) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hj' : j < 8 := hj
    rw [Nat.mod_eq_of_lt (a := 136 + 8 * (8 * k + i) + j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · intro k hk i hi
    rw [SumSpec.memOk_m stores (inputBelow _ (by omega)) (by omega)]

end Person.Conv.FastPath.PairCell.DotFold
