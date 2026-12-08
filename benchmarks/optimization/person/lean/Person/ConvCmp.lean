import Person.ConvPack

/-!
# The comparison of the two accumulators (cmp's core)

Both sides finish a cell the same way: the 32-bit accumulator, plus the bias (`addw`), through the
same requant call, offset and clamp, stored as a byte. So `FL = FR` reduces to the accumulators'
low 32 bits (requant congruence: the callee is never unfolded).

- L (person-orig): `acc = Σ_{k<D} mulw(addw(128, in_k), f_k)` with `addw` (32-bit), i.e. the 32-bit
  sum `accL D f x` of `x_k · f_k` (`x_k = in_k + 128 ∈ [0, 255]`, `f_k ∈ [-128, 127]`).
- R (nc_conv_body / nc_pair_dot): the packed words `f1_k · 2^24 + f0_k`, summed times `x_k` in 64
  bits, eight per pair_dot iteration (`accR`); lane 0 read back by `slli 40; srai 40`, lane 1 by
  `sub; srli 24`, low 32 bits.

`cmp_lanes`: lane 0 is `accL D f0 x`, lane 1 is `accL D f1 x` (ConvPack.isum_pack, lanes), for
`D = 8·D8 ≤ 256`; the eight-at-a-time order is the flat order (`bsum_group`).
-/
namespace Person.ConvCmp
open Person.ConvPack

/-- `Σ k < n, g k` in `BitVec w` (wrapping). -/
def bsum {w : Nat} : Nat → (Nat → BitVec w) → BitVec w
  | 0, _ => 0
  | n + 1, g => bsum n g + g n

theorem bsum_ofInt {w : Nat} (n : Nat) (g : Nat → Int) :
    bsum n (fun k => BitVec.ofInt w (g k)) = BitVec.ofInt w (isum n g) := by
  induction n with
  | zero => simp [bsum, isum]
  | succ n ih => simp only [bsum, isum, ih, BitVec.ofInt_add]

theorem bsum_add {w : Nat} (a : Nat) (g : Nat → BitVec w) :
    ∀ b, bsum (a + b) g = bsum a g + bsum b (fun u => g (a + u))
  | 0 => by simp [bsum]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 from rfl, bsum, bsum_add a g b, bsum, BitVec.add_assoc]

/-- **The sum order**: eight terms per step is the flat sum. -/
theorem bsum_group {w : Nat} (g : Nat → BitVec w) :
    ∀ n, bsum (8 * n) g = bsum n (fun t => bsum 8 (fun u => g (8 * t + u)))
  | 0 => by simp [bsum]
  | n + 1 => by
    rw [show 8 * (n + 1) = 8 * n + 8 by omega, bsum_add, bsum_group g n]; rfl

/-- L's accumulator: the 32-bit sum of `x_k · f_k` (`addw`/`mulw` keep the low 32 bits). -/
def accL (D : Nat) (f x : Nat → Int) : BitVec 32 :=
  bsum D (fun k => BitVec.ofInt 32 (x k) * BitVec.ofInt 32 (f k))

/-- R's 64-bit sum: pair_dot's fold, eight packed words times eight input values per step. -/
def accR (D8 : Nat) (f0 f1 x : Nat → Int) : BitVec 64 :=
  bsum D8 (fun t => bsum 8 (fun u =>
    BitVec.ofInt 64 (f1 (8 * t + u) * 2 ^ 24 + f0 (8 * t + u)) * BitVec.ofInt 64 (x (8 * t + u))))

theorem accL_eq (D : Nat) (f x : Nat → Int) :
    accL D f x = BitVec.ofInt 32 (isum D (fun k => f k * x k)) := by
  rw [← bsum_ofInt]
  unfold accL
  congr 1; funext k
  rw [BitVec.ofInt_mul, BitVec.mul_comm]

theorem accR_eq (D8 : Nat) (f0 f1 x : Nat → Int) :
    accR D8 f0 f1 x = BitVec.ofInt 64
      (isum (8 * D8) (fun k => f1 k * x k) * 2 ^ 24 + isum (8 * D8) (fun k => f0 k * x k)) := by
  rw [← isum_pack, ← bsum_ofInt, bsum_group]
  unfold accR
  congr 1; funext t; congr 1; funext u
  rw [BitVec.ofInt_mul]

theorem ofInt_setWidth (S : Int) : (BitVec.ofInt 64 S).setWidth 32 = BitVec.ofInt 32 S := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

/-- **The two lanes are L's accumulators** of channels `2j` (`f0`) and `2j+1` (`f1`). -/
theorem cmp_lanes (D8 : Nat) (hD : 8 * D8 ≤ 256) (f0 f1 x : Nat → Int)
    (hf0 : ∀ k < 8 * D8, -128 ≤ f0 k ∧ f0 k ≤ 127) (hx : ∀ k < 8 * D8, 0 ≤ x k ∧ x k ≤ 255) :
    ((accR D8 f0 f1 x <<< 40).sshiftRight 40).setWidth 32 = accL (8 * D8) f0 x ∧
    ((accR D8 f0 f1 x - (accR D8 f0 f1 x <<< 40).sshiftRight 40) >>> 24).setWidth 32
      = accL (8 * D8) f1 x := by
  have hfit := lane_fits (8 * D8) hD f0 x hf0 hx
  obtain ⟨l0, l1⟩ := lanes (isum (8 * D8) (fun k => f1 k * x k))
    (isum (8 * D8) (fun k => f0 k * x k)) hfit.1 hfit.2
  rw [accR_eq, l0, accL_eq, accL_eq, ofInt_setWidth]
  exact ⟨rfl, by rw [l1, ofInt_setWidth]⟩

end Person.ConvCmp
