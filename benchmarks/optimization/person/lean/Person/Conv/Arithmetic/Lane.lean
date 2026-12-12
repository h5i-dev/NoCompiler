import Std.Tactic.BVDecide

/-! # ConvPerChannel: the two 24-bit lanes of the pair-dot candidate

The candidate packs two output channels' weights into one 64-bit word, `w0 + 2^24·w1`, and
`nc_pair_dot` returns `P = Σ x·(w0 + 2^24·w1) = S0 + 2^24·S1` (mod 2^64). Each lane is then
extracted, `lo = sext24 P` (`slli 40; srai 40`), `hi = (P - lo) >>> 24` (`sub; srli 24`), and used
as a 32-bit value (`addw`). The original accumulates each channel in 32 bits (`mulw`/`addw`).
All that matters is the low 32 bits; the only bound is |S0| < 2^23 (`s0_bound`).

`bv_decide` proofs (axioms: `….bv_decide.ax_…`, see the README).
-/

namespace Person.Conv.Arithmetic.Lane

/-- The low lane: `sext24 (S0 + 2^24·S1)` is `S0` when `S0` fits in 24 signed bits. -/
theorem lo_lane (S0 S1 : BitVec 64)
    (hlo : BitVec.sle (-0x800000#64) S0) (hhi : BitVec.slt S0 0x800000#64) :
    ((S0 + (S1 <<< 24)) <<< 40).sshiftRight 40 = S0 := by
  bv_decide

/-- The high lane: `((S0 + 2^24·S1) - S0) >>> 24` has the low 32 bits of `S1`. -/
theorem hi_lane (S0 S1 : BitVec 64) :
    (((S0 + (S1 <<< 24)) - S0) >>> 24).setWidth 32 = S1.setWidth 32 := by
  bv_decide

/-- One term of the low lane: `x ∈ [0,255]` times `w ∈ [-128,127]` is in `[-32640, 32640]`. -/
theorem term_bound (x w : BitVec 8) :
    BitVec.sle (-32640#64) ((x.setWidth 64) * w.signExtend 64) ∧
      BitVec.sle ((x.setWidth 64) * w.signExtend 64) 32640#64 := by
  bv_decide

/-- A packed weight is `w0 + 2^24·w1` (`lb; lb; slli 24; add`). -/
theorem pack (w0 w1 : BitVec 8) :
    w1.signExtend 64 <<< 24 + w0.signExtend 64 =
      w0.signExtend 64 + (w1.signExtend 64 <<< 24) := by
  bv_decide

/-- One term of the packed product (ring algebra, by rewriting). -/
theorem term (X A B : BitVec 64) : X * (A + (B <<< 24)) = X * A + ((X * B) <<< 24) := by
  simp only [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_add, BitVec.mul_assoc]

end Person.Conv.Arithmetic.Lane
