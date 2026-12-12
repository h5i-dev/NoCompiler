import Std.Tactic.BVDecide

/-!
# The candidate's channel-pair packing (nc_conv_body / nc_pair_dot), as integer facts

nc_conv_body packs filter bytes `f1` (channel 2j+1) and `f0` (channel 2j) of input channel k into one
64-bit word `(sext f1 <<< 24) + sext f0`; nc_pair_dot sums `word_k * (in_k + 128)` over k < D in 64
bits. The lanes are read back with `slli 40; srai 40` (lane 0) and `sub; srli 24` + `sext.w`
(lane 1). This file: the 64-bit sum is `ofInt (S1 * 2^24 + S0)` with `S_l = Σ f_l k * x k`, and the
two read-backs give `S0` and `S1` exactly, since `|S0| < 2^23` (|f| ≤ 128, 0 ≤ x ≤ 255, D ≤ 256).
-/
namespace Person.Conv.Arithmetic.Pack

/-- `Σ k < n, g k` over `Int`. -/
def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => isum n g + g n

theorem isum_pack (n : Nat) (f0 f1 x : Nat → Int) :
    isum n (fun k => (f1 k * 2 ^ 24 + f0 k) * x k)
      = isum n (fun k => f1 k * x k) * 2 ^ 24 + isum n (fun k => f0 k * x k) := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    simp only [isum]
    rw [ih, Int.add_mul (f1 n * 2 ^ 24), Int.mul_right_comm (f1 n) (2 ^ 24) (x n)]
    omega

/-- One term's bound: an int8 times an offset input byte. -/
theorem term_bound (f x : Int) (hf0 : -128 ≤ f) (hf1 : f ≤ 127) (hx0 : 0 ≤ x) (hx1 : x ≤ 255) :
    -32640 ≤ f * x ∧ f * x ≤ 32385 := by
  constructor
  · have h1 : -128 * x ≤ f * x := Int.mul_le_mul_of_nonneg_right hf0 hx0
    omega
  · have h1 : f * x ≤ 127 * x := Int.mul_le_mul_of_nonneg_right hf1 hx0
    omega

theorem isum_bound (n : Nat) (f x : Nat → Int)
    (hf : ∀ k < n, -128 ≤ f k ∧ f k ≤ 127) (hx : ∀ k < n, 0 ≤ x k ∧ x k ≤ 255) :
    -32640 * n ≤ isum n (fun k => f k * x k) ∧ isum n (fun k => f k * x k) ≤ 32385 * n := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    have ih := ih (fun k hk => hf k (by omega)) (fun k hk => hx k (by omega))
    have ht := term_bound (f n) (x n) (hf n (by omega)).1 (hf n (by omega)).2
      (hx n (by omega)).1 (hx n (by omega)).2
    simp only [isum]
    push_cast
    omega

/-- Lane 0 sum fits in a signed 24-bit field (D ≤ 256). -/
theorem lane_fits (n : Nat) (hn : n ≤ 256) (f x : Nat → Int)
    (hf : ∀ k < n, -128 ≤ f k ∧ f k ≤ 127) (hx : ∀ k < n, 0 ≤ x k ∧ x k ≤ 255) :
    -2 ^ 23 ≤ isum n (fun k => f k * x k) ∧ isum n (fun k => f k * x k) < 2 ^ 23 := by
  have := isum_bound n f x hf hx
  omega

/-- The read-backs, on 64-bit words: lane 0 by `slli 40; srai 40`, lane 1 by `sub; srli 24`, low
32 bits. Only needs lane 0 in the signed 24-bit range. -/
theorem lanes_bv (A B : BitVec 64) (hlo : BitVec.sle (-0x800000#64) B) (hhi : BitVec.slt B 0x800000#64) :
    ((A * 0x1000000#64 + B) <<< 40).sshiftRight 40 = B ∧
    (((A * 0x1000000#64 + B) - B) >>> 24).setWidth 32 = A.setWidth 32 := by
  bv_decide

theorem lanes (S1 S0 : Int) (h0 : -2 ^ 23 ≤ S0) (h1 : S0 < 2 ^ 23) :
    ((BitVec.ofInt 64 (S1 * 2 ^ 24 + S0)) <<< 40).sshiftRight 40 = BitVec.ofInt 64 S0 ∧
    ((BitVec.ofInt 64 (S1 * 2 ^ 24 + S0) - BitVec.ofInt 64 S0) >>> 24).setWidth 32
      = (BitVec.ofInt 64 S1).setWidth 32 := by
  have e : BitVec.ofInt 64 (S1 * 2 ^ 24 + S0)
      = BitVec.ofInt 64 S1 * 0x1000000#64 + BitVec.ofInt 64 S0 := by
    rw [BitVec.ofInt_add, BitVec.ofInt_mul]; rfl
  rw [e]
  have hB : (BitVec.ofInt 64 S0).toInt = S0 := by
    rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le_mul_two <;> simp <;> omega
  have c1 : (-0x800000#64 : BitVec 64).toInt = -8388608 := by decide
  have c2 : (0x800000#64 : BitVec 64).toInt = 8388608 := by decide
  apply lanes_bv
  · rw [BitVec.sle_iff_toInt_le, hB, c1]; omega
  · rw [BitVec.slt_iff_toInt_lt, hB, c2]; omega

end Person.Conv.Arithmetic.Pack
