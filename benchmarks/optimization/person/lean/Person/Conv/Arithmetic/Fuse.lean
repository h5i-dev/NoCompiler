import Person.Conv.Arithmetic.Cell
import Person.Conv.Arithmetic.Lane
open NoCompiler.ISA.RV64

/-! # ConvPerChannel: two channels in one 64-bit dot product

`nc_pair_dot` sums `(x + 128) · (w0 + 2^24·w1)` over the input bytes `x` and the packed weights
(`pdot`). For at most 256 terms its low and high 24-bit lanes (as the patch extracts them) are the
two channels' 32-bit dot products of the original (`Person.Conv.Arithmetic.Cell.dot`): `fuse_lo`, `fuse_hi`.
-/

namespace Person.Conv.Arithmetic.Fuse
open NoCompiler Person.Conv.Arithmetic.Cell

/-- An input byte as `nc_pair_dot` uses it: `lb` then `+128`. -/
def xin (M : Word → Byte) (x : Word) (i : Nat) : BitVec 64 :=
  (M (x + BitVec.ofNat 64 i)).signExtend 64 + 128

/-- A packed weight: `w0 + 2^24·w1` (`lb; lb; slli 24; add`). -/
def wpk (M : Word → Byte) (f0 f1 : Word) (i : Nat) : BitVec 64 :=
  (M (f0 + BitVec.ofNat 64 i)).signExtend 64 + ((M (f1 + BitVec.ofNat 64 i)).signExtend 64 <<< 24)

/-- The packed dot product of the first `n` terms. -/
def pdot (M : Word → Byte) (x f0 f1 : Word) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => pdot M x f0 f1 n + xin M x n * wpk M f0 f1 n

/-- One channel's dot product in 64 bits. -/
def cdot (M : Word → Byte) (x f : Word) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => cdot M x f n + xin M x n * (M (f + BitVec.ofNat 64 n)).signExtend 64

/-- One step of `pdot_split` (ring algebra). -/
theorem split_step (C0 C1 X A B : BitVec 64) :
    C0 + (C1 <<< 24) + X * (A + (B <<< 24)) = C0 + X * A + ((C1 + X * B) <<< 24) := by
  simp only [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_add, BitVec.add_mul, BitVec.mul_assoc]
  ac_rfl

theorem pdot_split (M : Word → Byte) (x f0 f1 : Word) :
    ∀ n, pdot M x f0 f1 n = cdot M x f0 n + (cdot M x f1 n <<< 24)
  | 0 => by simp [pdot, cdot]
  | n + 1 => by rw [pdot, cdot, cdot, pdot_split M x f0 f1 n, wpk, split_step]

/-- One step of `cdot_trunc`, on the bytes. -/
theorem trunc_step (C : BitVec 64) (D : BitVec 32) (a b : BitVec 8) (h : C.setWidth 32 = D) :
    (C + (a.signExtend 64 + 128) * b.signExtend 64).setWidth 32 =
      D + b.signExtend 32 * (a.signExtend 32 + 128) := by
  subst h; bv_decide

/-- The 32-bit truncation of a channel's 64-bit dot product is the original's. -/
theorem cdot_trunc (M : Word → Byte) (x f : Word) :
    ∀ n, (cdot M x f n).setWidth 32 = dot M x f n
  | 0 => by simp [cdot, dot]
  | n + 1 => by
    rw [cdot, dot, xin, s8, s8]
    exact trunc_step _ _ _ _ (cdot_trunc M x f n)

/-- One step of `cdot_bound`: a term is in `[-32640, 32640]`. -/
theorem bound_step (C K : BitVec 64) (a b : BitVec 8) (hK : K ≤ 8323200#64)
    (h1 : BitVec.sle (-K) C) (h2 : BitVec.sle C K) :
    BitVec.sle (-(K + 32640)) (C + (a.signExtend 64 + 128) * b.signExtend 64) ∧
      BitVec.sle (C + (a.signExtend 64 + 128) * b.signExtend 64) (K + 32640) := by
  bv_decide

/-- A channel's 64-bit dot product of `n ≤ 256` terms is in `[-32640·n, 32640·n]`. -/
theorem cdot_bound (M : Word → Byte) (x f : Word) :
    ∀ n, n ≤ 256 → BitVec.sle (-BitVec.ofNat 64 (32640 * n)) (cdot M x f n) ∧
      BitVec.sle (cdot M x f n) (BitVec.ofNat 64 (32640 * n))
  | 0, _ => by simp [cdot]
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := cdot_bound M x f n (by omega)
    have hK : BitVec.ofNat 64 (32640 * n) ≤ 8323200#64 := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      show 32640 * n ≤ 8323200; omega
    have e : BitVec.ofNat 64 (32640 * (n + 1)) = BitVec.ofNat 64 (32640 * n) + 32640 := by
      rw [Nat.mul_succ, BitVec.ofNat_add]; rfl
    rw [e, cdot, xin]
    exact bound_step _ _ _ _ hK h1 h2

/-- The low lane's precondition from the bound. -/
theorem lane_range (S K : BitVec 64) (hK : K ≤ 8355840#64) (h1 : BitVec.sle (-K) S)
    (h2 : BitVec.sle S K) : BitVec.sle (-0x800000#64) S ∧ BitVec.slt S 0x800000#64 := by
  bv_decide

/-- The low lane is channel `f0`'s dot product (at most 256 terms). -/
theorem fuse_lo (M : Word → Byte) (x f0 f1 : Word) (n : Nat) (hn : n ≤ 256) :
    (((pdot M x f0 f1 n) <<< 40).sshiftRight 40).setWidth 32 = dot M x f0 n := by
  obtain ⟨h1, h2⟩ := cdot_bound M x f0 n hn
  have hK : BitVec.ofNat 64 (32640 * n) ≤ 8355840#64 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show 32640 * n ≤ 8355840; omega
  obtain ⟨r1, r2⟩ := lane_range _ _ hK h1 h2
  rw [pdot_split, Person.Conv.Arithmetic.Lane.lo_lane _ _ r1 r2, cdot_trunc]

/-- The low lane as a 64-bit value is channel `f0`'s 64-bit dot product. -/
theorem lane_lo64 (M : Word → Byte) (x f0 f1 : Word) (n : Nat) (hn : n ≤ 256) :
    ((pdot M x f0 f1 n) <<< 40).sshiftRight 40 = cdot M x f0 n := by
  obtain ⟨h1, h2⟩ := cdot_bound M x f0 n hn
  have hK : BitVec.ofNat 64 (32640 * n) ≤ 8355840#64 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show 32640 * n ≤ 8355840; omega
  obtain ⟨r1, r2⟩ := lane_range _ _ hK h1 h2
  rw [pdot_split, Person.Conv.Arithmetic.Lane.lo_lane _ _ r1 r2]

/-- The high lane (`(P - lo) >>> 24`, with `lo` the low lane) is channel `f1`'s dot product. -/
theorem fuse_hi (M : Word → Byte) (x f0 f1 : Word) (n : Nat) (hn : n ≤ 256) :
    (((pdot M x f0 f1 n) - ((pdot M x f0 f1 n) <<< 40).sshiftRight 40) >>> 24).setWidth 32 =
      dot M x f1 n := by
  rw [lane_lo64 M x f0 f1 n hn, pdot_split, Person.Conv.Arithmetic.Lane.hi_lane, cdot_trunc]

end Person.Conv.Arithmetic.Fuse
