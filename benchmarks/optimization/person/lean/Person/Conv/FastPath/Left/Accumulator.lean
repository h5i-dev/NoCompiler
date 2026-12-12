import Person.Conv.FastPath.Folds
import NoCompiler.Rel.Summary.JumpValues

/-! L's sum jump's result is `accL` (sign-extended), given its pins and its memory on the rows. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder Person.Conv.FastPath.Compare

/-- L's sum step. -/
def gL : Tm := .rwop .mulw (.rwop .addw (.var 37) (.ld .lb (.mvar 1) (.rop .add (.var 34) (.var 32))))
  (.ld .lb (.mvar 1) (.rop .add (.var 35) (.var 32)))

/-- L's sum jump's pins, in terms of the oc head (`b = 0`): counter and accumulator 0, bound `D`,
    input offset 128, input row `IN + (y·W + x)·D`, filter row `FL + oc·D`. -/
def tgL : List (Nat × Tm) :=
  [(32, .lit 0), (33, .lit 0), (37, .lit 128), (36, .var 31),
   (34, .rop .add (.var 14) (.rop .mul (.rop .add (.rop .mul (.var 33) (.var 4)) (.var 34)) (.var 31))),
   (35, .rop .add (.var 16) (.rop .mul (.var 35) (.var 31)))]

theorem lb_val (m : Word → Byte) (a : Word) : loadVal .lb m a = (m a).signExtend 64 := by
  show (BitVec.ofNat 8 ((m a).toNat + 256 * 0)).signExtend 64 = _
  rw [Nat.mul_zero, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem wfold_congr {op : Word → Word → Word} : ∀ (n : Nat) (A : Word) (f g : Nat → Word),
    (∀ i, i < n → f i = g i) → wfold op A f n = wfold op A g n
  | 0, _, _, _, _ => rfl
  | n + 1, A, f, g, h => by
    simp only [wfold]; rw [h 0 (by omega)]
    exact wfold_congr n _ _ _ fun i hi => h (i + 1) (by omega)

theorem sext_lo (x : BitVec 32) : ((x.signExtend 64).setWidth 32).signExtend 64 = x.signExtend 64 := by
  bv_decide

theorem wfold_addw_sext (n : Nat) (A : Word) (f : Nat → Word) :
    wfold (evalRW .addw) A f (n + 1) = ((wfold (evalRW .addw) A f (n + 1)).setWidth 32).signExtend 64 := by
  rw [NoCompiler.Rel.Reorder.wfold_addw, sext_lo]

theorem rhs_accL {IN FLb : Word} {D p oc : Nat} (J : SumSpec) (oA : Rel.Side) (ρ : Env) (m : Word → Byte)
    (hg : J.g = gL) (hN : J.N = .var 36) (hk : J.k = 32) (ha : J.a = 33) (hw : J.w32 = true)
    (h32 : (J.bEnv oA ρ).w 32 = 0) (h33 : (J.bEnv oA ρ).w 33 = 0) (h37 : (J.bEnv oA ρ).w 37 = 128)
    (h36 : (J.bEnv oA ρ).w 36 = BitVec.ofNat 64 D) (hD : 1 ≤ D)
    (h34 : (J.bEnv oA ρ).w 34 = IN + BitVec.ofNat 64 (p * D))
    (h35 : (J.bEnv oA ρ).w 35 = FLb + BitVec.ofNat 64 (oc * D)) (hDlt : D < 2 ^ 64)
    (hmI : ∀ i, i < D → (J.bEnv oA ρ).m 1 (IN + BitVec.ofNat 64 (p * D + i)) = m (IN + BitVec.ofNat 64 (p * D + i)))
    (hmF : ∀ i, i < D → (J.bEnv oA ρ).m 1 (FLb + BitVec.ofNat 64 (oc * D + i)) = m (FLb + BitVec.ofNat 64 (oc * D + i))) :
    J.rhs oA ρ = (accL D (fW m FLb D oc) (xIn m IN D p)).signExtend 64 := by
  have hop : J.op = evalRW .addw := by funext x y; simp [SumSpec.op, hw]
  have hn : (J.N.W (J.bEnv oA ρ)).toNat - ((J.bEnv oA ρ).w J.k).toNat = D := by
    rw [hN, hk, Tm.W_var, h36, h32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDlt]; simp
  have hf : ∀ i, i < (J.N.W (J.bEnv oA ρ)).toNat - ((J.bEnv oA ρ).w J.k).toNat → J.G (J.bEnv oA ρ) ((J.bEnv oA ρ).w J.k + BitVec.ofNat 64 i) =
      evalRW .mulw (evalRW .addw 128#64 ((m (IN + BitVec.ofNat 64 (p * D + i))).signExtend 64))
        ((m (FLb + BitVec.ofNat 64 (oc * D + i))).signExtend 64) := by
    intro i hi
    rw [hn] at hi
    simp only [SumSpec.G, hg, hk, gL, Tm.W_rwop, Tm.W_ld, Tm.W_rop, Tm.W_var, Tm.M_mvar, evalR,
      lb_val, Nat.reduceEqDiff, reduceIte, h34, h35, h37, h32, BitVec.zero_add]
    have z : ∀ y : Word, (0 : Word) + y = y := fun y => by simp
    rw [z, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hmI i hi, hmF i hi]
    rfl
  unfold SumSpec.rhs
  simp only []
  rw [wfold_congr _ _ _ _ hf, hn, hop, ha, h33]
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  rw [wfold_addw_sext]
  congr 1
  have := Person.Conv.FastPath.Folds.accL_fold m IN FLb (n + 1) p oc
  simp only [BitVec.ofNat_add, BitVec.add_assoc] at this ⊢
  exact this

end Person.ConvNest
