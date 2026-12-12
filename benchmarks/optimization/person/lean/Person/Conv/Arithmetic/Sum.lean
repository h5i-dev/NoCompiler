import Person.Conv.Arithmetic.Fuse
import Person.Conv.FastPath.PairDot
open NoCompiler.ISA.RV64

/-! # ConvPerChannel: the two accumulator sums are the same channel's dot product

The sum rule (`NoCompiler.Rel.Reorder.sum_sound`, rel/reorder-sum) summarizes a counter loop as
the fold of its update over the iterations. For the original's `ic` loop (an `addw` update) that is
the sign extension of `wsum32 G D`, where `G c` is what one iteration adds (`wfold_addw`). The
candidate's accumulator is `nc_pair_dot`'s result `pd` over the packed weights
(`Person.Conv.FastPath.PairDot.pair_dot`).

These lemmas equate them, lane by lane, for the hand goals of the per-cell certificate:
- `orig_sum`: the original's 32-bit sum is `Person.Conv.Arithmetic.Cell.dot` of the channel's filter row;
- `pd_pdot`: `pd` over a buffer holding the packed weights is `Person.Conv.Arithmetic.Fuse.pdot`;
- `lane_lo_sum` / `lane_hi_sum`: the candidate's two lanes (as it extracts them) are the original's
  two sums (`Person.Conv.Arithmetic.Fuse.fuse_lo` / `fuse_hi`, at most 256 terms).

`wsum32` is the same definition as `NoCompiler.Rel.Reorder.wsum32` (they meet by `rfl` once
rel/reorder-sum is in the base). `bv_decide` (example library) for the one-term identity.
-/

namespace Person.Conv.Arithmetic.Sum
open NoCompiler Person.Conv.Arithmetic.Cell Person.Conv.Arithmetic.Fuse

/-- `Σ_{i<n}` of the low 32 bits (as `NoCompiler.Rel.Reorder.wsum32`). -/
def wsum32 (f : Nat → Word) : Nat → BitVec 32
  | 0 => 0
  | n + 1 => (f 0).setWidth 32 + wsum32 (fun i => f (i + 1)) n

theorem wsum32_snoc : ∀ (n : Nat) (f : Nat → Word), wsum32 f (n + 1) = wsum32 f n + (f n).setWidth 32
  | 0, f => by simp [wsum32]
  | n + 1, f => by
    rw [wsum32, wsum32_snoc n (fun i => f (i + 1)), wsum32, BitVec.add_assoc]

/-- The original's sum of `D` iterations is the channel's dot product, when each iteration adds
    (in its low 32 bits) the term `w·(x + 128)`. -/
theorem orig_sum (M : Word → Byte) (x f : Word) (G : Nat → Word) :
    ∀ n, (∀ i < n, (G i).setWidth 32 =
      s8 M (f + BitVec.ofNat 64 i) * (s8 M (x + BitVec.ofNat 64 i) + 128)) →
      wsum32 G n = dot M x f n
  | 0, _ => rfl
  | n + 1, h => by
    rw [wsum32_snoc, dot, orig_sum M x f G n (fun i hi => h i (by omega)), h n (by omega)]

/-- The original's iteration term (`addw s1, s10, s1; mulw a4, s1, a4` with `s10 = 128`, both
    bytes loaded by `lb`) in its low 32 bits. -/
theorem orig_term (a b : BitVec 8) :
    (((((128#64).setWidth 32 + (a.signExtend 64).setWidth 32).signExtend 64).setWidth 32 *
        (b.signExtend 64).setWidth 32).signExtend 64).setWidth 32 =
      b.signExtend 32 * (a.signExtend 32 + 128) := by
  bv_decide

theorem lb_eq (M : Word → Byte) (a : Word) : loadVal .lb M a = (M a).signExtend 64 := by
  simp only [loadVal, Machine.readLE]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (M a).isLt]

/-- `nc_pair_dot` over a buffer holding the packed weights of rows `f0` and `f1`. -/
theorem pd_pdot (M : Word → Byte) (x w f0 f1 : Word) :
    ∀ n, (∀ i < n, loadVal .ld M (w + BitVec.ofNat 64 (8 * i)) = wpk M f0 f1 i) →
      Person.Conv.FastPath.PairDot.pd M x w n = pdot M x f0 f1 n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Person.Conv.FastPath.PairDot.pd, pdot, pd_pdot M x w f0 f1 n (fun i hi => h i (by omega)), h n (by omega),
      lb_eq, xin, BitVec.mul_comm]; rfl

/-- **The low lane** (`slli 40; srai 40`, then the low 32 bits) is the original's sum for row
    `f0`. -/
theorem lane_lo_sum (M : Word → Byte) (x f0 f1 : Word) (G : Nat → Word) (n : Nat) (hn : n ≤ 256)
    (hG : ∀ i < n, (G i).setWidth 32 =
      s8 M (f0 + BitVec.ofNat 64 i) * (s8 M (x + BitVec.ofNat 64 i) + 128)) :
    (((pdot M x f0 f1 n) <<< 40).sshiftRight 40).setWidth 32 = wsum32 G n := by
  rw [fuse_lo M x f0 f1 n hn, orig_sum M x f0 G n hG]

/-- **The high lane** (`(pd − lo) >>> 24`, then the low 32 bits) is the original's sum for row
    `f1`. -/
theorem lane_hi_sum (M : Word → Byte) (x f0 f1 : Word) (G : Nat → Word) (n : Nat) (hn : n ≤ 256)
    (hG : ∀ i < n, (G i).setWidth 32 =
      s8 M (f1 + BitVec.ofNat 64 i) * (s8 M (x + BitVec.ofNat 64 i) + 128)) :
    (((pdot M x f0 f1 n) - ((pdot M x f0 f1 n) <<< 40).sshiftRight 40) >>> 24).setWidth 32 =
      wsum32 G n := by
  rw [fuse_hi M x f0 f1 n hn, orig_sum M x f1 G n hG]

end Person.Conv.Arithmetic.Sum
