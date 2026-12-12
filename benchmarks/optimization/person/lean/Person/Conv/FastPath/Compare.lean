import Person.Conv.Arithmetic.Pack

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

`cmp_lanes`: lane 0 is `accL D f0 x`, lane 1 is `accL D f1 x` (Person.Conv.Arithmetic.Pack.isum_pack, lanes), for
`D = 8·D8 ≤ 256`; the eight-at-a-time order is the flat order (`bsum_group`).
-/
namespace Person.Conv.FastPath.Compare
open Person.Conv.Arithmetic.Pack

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

/-! ## The closed forms and their comparison

The params (entry registers, RC's `param`s): input `IN`, filter `FL`, depth `D = 8·D8`, out depth
`OD`. Output byte `i` is pixel `p = i / OD`, channel `oc = i % OD`. Its finish `fin` (bias if any,
requant `rq` — the shared callee, never unfolded —, offset, clamp, low byte) is the same on both
sides; only the accumulator differs: L's ic sum of channel `oc`, R's lane `oc % 2` of channel pair
`oc / 2`. -/

/-- A byte of memory as a signed value. -/
def sb (m : BitVec 64 → BitVec 8) (a : BitVec 64) : Int := (m a).toInt

/-- Input value `k` of pixel `p` (offset by 128) and filter value `k` of channel `oc`. -/
def xIn (m : BitVec 64 → BitVec 8) (IN : BitVec 64) (D p : Nat) (k : Nat) : Int :=
  sb m (IN + BitVec.ofNat 64 (p * D + k)) + 128
def fW (m : BitVec 64 → BitVec 8) (FL : BitVec 64) (D oc : Nat) (k : Nat) : Int :=
  sb m (FL + BitVec.ofNat 64 (oc * D + k))

/-- L's closed form of out byte `i`, given the finish. -/
def FL (fin : Nat → BitVec 32 → BitVec 8) (m : BitVec 64 → BitVec 8) (IN FLb : BitVec 64)
    (D8 OD i : Nat) : BitVec 8 :=
  fin (i % OD) (accL (8 * D8) (fW m FLb (8 * D8) (i % OD)) (xIn m IN (8 * D8) (i / OD)))

/-- R's lane `l` of a 64-bit pair sum. -/
def lane (S : BitVec 64) : Nat → BitVec 32
  | 0 => ((S <<< 40).sshiftRight 40).setWidth 32
  | _ => ((S - (S <<< 40).sshiftRight 40) >>> 24).setWidth 32

/-- R's closed form of out byte `i`, given the finish. -/
def FR (fin : Nat → BitVec 32 → BitVec 8) (m : BitVec 64 → BitVec 8) (IN FLb : BitVec 64)
    (D8 OD i : Nat) : BitVec 8 :=
  fin (i % OD) (lane (accR D8 (fW m FLb (8 * D8) (2 * (i % OD / 2)))
    (fW m FLb (8 * D8) (2 * (i % OD / 2) + 1)) (xIn m IN (8 * D8) (i / OD))) (i % OD % 2))

theorem sb_range (m : BitVec 64 → BitVec 8) (a : BitVec 64) : -128 ≤ sb m a ∧ sb m a ≤ 127 := by
  unfold sb; have := BitVec.toInt_lt (x := m a); have := BitVec.le_toInt (x := m a)
  simp at *; omega

/-- **cmp**: the two closed forms agree on every out byte (`D = 8·D8 ≤ 256`). -/
theorem cmp (fin : Nat → BitVec 32 → BitVec 8) (m : BitVec 64 → BitVec 8) (IN FLb : BitVec 64)
    (D8 OD i : Nat) (hD : 8 * D8 ≤ 256) :
    FL fin m IN FLb D8 OD i = FR fin m IN FLb D8 OD i := by
  unfold FL FR
  congr 1
  have hf : ∀ c, ∀ k < 8 * D8, -128 ≤ fW m FLb (8 * D8) c k ∧ fW m FLb (8 * D8) c k ≤ 127 :=
    fun c k _ => sb_range m _
  have hx : ∀ k < 8 * D8, 0 ≤ xIn m IN (8 * D8) (i / OD) k ∧ xIn m IN (8 * D8) (i / OD) k ≤ 255 := by
    intro k _; have := sb_range m (IN + BitVec.ofNat 64 (i / OD * (8 * D8) + k)); unfold xIn; omega
  obtain ⟨l0, l1⟩ := cmp_lanes D8 hD _ (fW m FLb (8 * D8) (2 * (i % OD / 2) + 1)) _ (hf _) hx
  have hoc : i % OD = 2 * (i % OD / 2) + i % OD % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one (i % OD) with h | h
  · rw [h]; simp only [lane]; rw [l0]; congr 2; omega
  · rw [h]; simp only [lane]; rw [l1]; congr 2; omega

end Person.Conv.FastPath.Compare
