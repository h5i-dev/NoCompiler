import Person.Conv.Guard.Basic
import Std.Tactic.BVDecide
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # `Guard` in plain form

`spec_of_guard : Guard s → Spec s`: what `nc_conv_guard` returning nonzero means, over the entry
registers and memory. Every pointer it reads is 4-aligned. The shapes are `1 × H × W × D` (input),
`OD × 1 × 1 × D` (filter) and `1 × H × W × OD` (output). Strides are 1, padding is 0 and the input
offset is 128. `1 ≤ H, W ≤ 128`, `1 ≤ D ≤ 256` with `8 ∣ D`, and `1 ≤ OD ≤ 256` with `2 ∣ OD`. The
output's `H·W·OD` bytes miss the input, the filter, the bias (if any), the multipliers and the
shifts.

The proof unfolds the guard's terms (`okTm`, `alTm`: the certificate's, checked equal by
`native_decide`), turns its `mulhu`/`srl` of 2^32-shifted words into 32-bit products, and leaves
the bit-level facts to `bv_decide`.
-/

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

set_option maxRecDepth 100000

def okTm : Tm := (.br .beq (.rop .and (.rop .and (.rop .and (.rop .and (.rop .and (.b2w (.br .beq (.rop .or (.rop .xor (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64))) (.ld .lw (.mvar 0) (.rop .add (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x8#64))) (.lit 0x10#64)))) (.rop .or (.rop .xor (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0xc#64))) (.ld .lw (.mvar 0) (.rop .add (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x8#64))) (.lit 0xc#64)))) (.rop .or (.rop .xor (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0x8#64))) (.ld .lw (.mvar 0) (.rop .add (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x8#64))) (.lit 0x8#64)))) (.rop .or (.rop .xor (.lit 0x1#64) (.ld .lw (.mvar 0) (.rop .add (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x8#64))) (.lit 0x4#64)))) (.rop .or (.rop .xor (.lit 0x1#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0x4#64)))) (.rop .or (.rop .or (.rop .xor (.lit 0x1#64) (.ld .lhu (.mvar 0) (.rop .add (.var 10) (.lit 0xc#64)))) (.rop .or (.rop .xor (.lit 0x1#64) (.ld .lhu (.mvar 0) (.rop .add (.var 10) (.lit 0xa#64)))) (.rwop .addw (.rop .or (.rop .xor (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x10#64))) (.ld .lwu (.mvar 0) (.rop .add (.var 13) (.lit 0x10#64)))) (.rop .or (.rop .xor (.lit 0x1#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x8#64)))) (.rop .xor (.lit 0x1#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0xc#64)))))) (.lit 0x0#64)))) (.rop .or (.ld .lhu (.mvar 0) (.rop .add (.var 10) (.lit 0x2#64))) (.ld .lhu (.mvar 0) (.rop .add (.var 10) (.lit 0x4#64)))))))))) (.lit 0x0#64))) (.b2w (.br .bltu (.rop .or (.rwop .addw (.rop .sub (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0x8#64))) (.lit 0x1#64)) (.lit 0x0#64)) (.rwop .addw (.rop .sub (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0xc#64))) (.lit 0x1#64)) (.lit 0x0#64))) (.lit 0x80#64)))) (.b2w (.br .bltu (.rwop .addw (.rop .sub (.ld .lwu (.mvar 0) (.rop .add (.var 13) (.lit 0x10#64))) (.lit 0x1#64)) (.lit 0x0#64)) (.lit 0x100#64)))) (.b2w (.br .beq (.rop .and (.lit 0x7#64) (.ld .lwu (.mvar 0) (.rop .add (.var 13) (.lit 0x10#64)))) (.lit 0x0#64)))) (.b2w (.br .bltu (.rwop .addw (.rop .sub (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64))) (.lit 0x1#64)) (.lit 0x0#64)) (.lit 0x100#64)))) (.rop .and (.rop .andn (.rop .and (.rop .or (.rop .and (.b2w (.br .bltu (.var 12) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64))))) (.b2w (.bnot (.br .bltu (.rop .add (.rop .mul (.lit 0xffffffffffffffff#64) (.var 12)) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))) (.sh .srli (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64)))) 30))))) (.rop .and (.b2w (.bnot (.br .bltu (.var 12) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))))) (.b2w (.bnot (.br .bltu (.rop .sub (.var 12) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))) (.rop .mul (.rop .mulhu (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0xc#64)))) (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0x8#64))))) (.sh .srli (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64)))) 32))))))) (.rop .and (.rop .or (.rop .and (.b2w (.br .bltu (.var 11) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64))))) (.b2w (.bnot (.br .bltu (.rop .add (.rop .mul (.lit 0xffffffffffffffff#64) (.var 11)) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))) (.sh .srli (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64)))) 30))))) (.rop .and (.b2w (.bnot (.br .bltu (.var 11) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))))) (.b2w (.bnot (.br .bltu (.rop .sub (.var 11) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))) (.rop .mul (.rop .mulhu (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0xc#64)))) (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0x8#64))))) (.sh .srli (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64)))) 32))))))) (.rop .and (.rop .or (.rop .or (.rop .and (.b2w (.br .bltu (.ld .ld (.mvar 0) (.var 2)) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64))))) (.b2w (.bnot (.br .bltu (.rop .add (.rop .mul (.lit 0xffffffffffffffff#64) (.ld .ld (.mvar 0) (.var 2))) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))) (.sh .srli (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64)))) 30))))) (.rop .and (.b2w (.bnot (.br .bltu (.rop .sub (.ld .ld (.mvar 0) (.var 2)) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))) (.rop .mul (.rop .mulhu (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0xc#64)))) (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0x8#64))))) (.sh .srli (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64)))) 32))))) (.b2w (.bnot (.br .bltu (.ld .ld (.mvar 0) (.var 2)) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))))))) (.b2w (.br .beq (.ld .ld (.mvar 0) (.var 2)) (.lit 0x0#64)))) (.rop .and (.rop .or (.rop .and (.b2w (.br .bltu (.var 14) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64))))) (.b2w (.bnot (.br .bltu (.rop .add (.rop .mul (.lit 0xffffffffffffffff#64) (.var 14)) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))) (.rop .mul (.rop .mulhu (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0xc#64)))) (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0x8#64))))) (.ld .lwu (.mvar 0) (.rop .add (.var 13) (.lit 0x10#64)))))))) (.rop .and (.b2w (.bnot (.br .bltu (.var 14) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))))) (.b2w (.bnot (.br .bltu (.rop .sub (.var 14) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))) (.rop .mul (.rop .mulhu (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0xc#64)))) (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0x8#64))))) (.sh .srli (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64)))) 32))))))) (.rop .or (.rop .and (.b2w (.br .bltu (.var 16) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64))))) (.b2w (.bnot (.br .bltu (.rop .add (.rop .mul (.lit 0xffffffffffffffff#64) (.var 16)) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))) (.rop .mul (.sh .srli (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64)))) 32) (.ld .lwu (.mvar 0) (.rop .add (.var 13) (.lit 0x10#64)))))))) (.rop .and (.b2w (.bnot (.br .bltu (.var 16) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))))) (.b2w (.bnot (.br .bltu (.rop .sub (.var 16) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x10#64)))) (.rop .mul (.rop .mulhu (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0xc#64)))) (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 13) (.lit 0x8#64))))) (.sh .srli (.rop .mul (.lit 0x100000000#64) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64)))) 32))))))))))) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 0x4#64)))) (.b2w (.br .beq (.rop .sub (.ld .lw (.mvar 0) (.rop .add (.var 10) (.lit 0x14#64))) (.lit 0x80#64)) (.lit 0x0#64))))) (.lit 0x0#64))
def alTm : Tm := (.br .beq (.rop .and (.lit 0x3#64) (.rop .or (.rop .or (.rop .or (.var 15) (.rop .or (.var 13) (.rop .or (.var 12) (.rop .or (.var 10) (.var 11))))) (.ld .ld (.mvar 0) (.var 2))) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x8#64))))) (.lit 0x0#64))


theorem ok_eq : okZeroT = okTm := by native_decide
theorem al_eq : alignedT = alTm := by native_decide

def r32 (m : Word → Byte) (a : Word) : BitVec 32 := BitVec.ofNat 32 (readLE m a 4)

/-- The signed 32-bit requant shifts at the conv entry. -/
def ShiftData (m : Word → Byte) (base : Word) (channels : Nat) : Prop :=
  ∀ i, i < channels →
    let shift := r32 m (base + BitVec.ofNat 64 (4 * i))
    (-31 : Int) ≤ shift.toInt ∧ shift.toInt ≤ 31

def r16 (m : Word → Byte) (a : Word) : BitVec 16 := BitVec.ofNat 16 (readLE m a 2)

theorem lw_eq (m : Word → Byte) (a : Word) : loadVal .lw m a = (r32 m a).signExtend 64 := rfl
theorem lwu_eq (m : Word → Byte) (a : Word) : loadVal .lwu m a = (r32 m a).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := Machine.readLE_lt m a 4
  simp only [loadVal, read32, r32, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega
theorem lhu_eq (m : Word → Byte) (a : Word) : loadVal .lhu m a = (r16 m a).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := Machine.readLE_lt m a 2
  simp only [loadVal, read16, r16, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The high word of `(2^32·x)·(2^32·y)` is `(x mod 2^32)·(y mod 2^32)` (below 2^64). -/
theorem mulhu_shl32 (x y : BitVec 64) :
    (mulhUU ((4294967296 : BitVec 64) * x) ((4294967296 : BitVec 64) * y)) =
      ((x &&& (4294967295 : BitVec 64)) * (y &&& (4294967295 : BitVec 64))) := by
  apply BitVec.eq_of_toNat_eq
  have hx' := x.isLt; have hy' := y.isLt
  simp only [mulhUU, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_and, Nat.shiftRight_eq_div_pow,
    show (4294967296 : BitVec 64).toNat = 4294967296 from rfl,
    show (4294967295 : BitVec 64).toNat = 4294967295 from rfl]
  generalize x.toNat = a at *
  generalize y.toNat = b at *
  have ma : a &&& 4294967295 = a % 4294967296 := Nat.and_two_pow_sub_one_eq_mod a 32
  have mb : b &&& 4294967295 = b % 4294967296 := Nat.and_two_pow_sub_one_eq_mod b 32
  rw [ma, mb]
  have ea : 4294967296 * a % 2 ^ 64 = 4294967296 * (a % 4294967296) := by
    rw [show (2 : Nat) ^ 64 = 4294967296 * 4294967296 from rfl, Nat.mul_mod_mul_left]
  have eb : 4294967296 * b % 2 ^ 64 = 4294967296 * (b % 4294967296) := by
    rw [show (2 : Nat) ^ 64 = 4294967296 * 4294967296 from rfl, Nat.mul_mod_mul_left]
  rw [ea, eb]
  generalize a % 4294967296 = p at *
  generalize b % 4294967296 = q at *
  have hp : p < 4294967296 := by omega
  have hq : q < 4294967296 := by omega
  have hpq : p * q < 4294967296 * 4294967296 := Nat.mul_lt_mul'' hp hq
  have h1 : 4294967296 * p * (4294967296 * q) = (p * q) * 2 ^ 64 := by
    rw [show (2 : Nat) ^ 64 = 4294967296 * 4294967296 from rfl, Nat.mul_mul_mul_comm, Nat.mul_comm]
  have h2 : (p * q) * 2 ^ 64 < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 4294967296 * 4294967296 * 2 ^ 64 from rfl]
    exact Nat.mul_lt_mul_of_pos_right hpq (by decide)
  rw [Nat.mod_eq_of_lt (show 4294967296 * p < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show 4294967296 * q < 2 ^ 128 by omega), h1, Nat.mod_eq_of_lt h2,
    Nat.mul_div_cancel _ (by decide)]

theorem mulhu_sx (x y : BitVec 32) :
    mulhUU (4294967296#64 * x.signExtend 64) (4294967296#64 * y.signExtend 64) =
      x.setWidth 64 * y.setWidth 64 := by
  have h := mulhu_shl32 (x.signExtend 64) (y.signExtend 64)
  have hx : x.signExtend 64 &&& (4294967295 : BitVec 64) = x.setWidth 64 := by bv_decide
  have hy : y.signExtend 64 &&& (4294967295 : BitVec 64) = y.setWidth 64 := by bv_decide
  rw [hx, hy] at h; exact h
theorem srl32_sx (x : BitVec 32) : (4294967296#64 * x.signExtend 64) >>> 32 = x.setWidth 64 := by
  bv_decide
theorem srl30_sx (x : BitVec 32) : (4294967296#64 * x.signExtend 64) >>> 30 = 4#64 * x.setWidth 64 := by
  bv_decide


theorem bool64_eq (b : Bool) : bool64 b = (BitVec.ofBool b).setWidth 64 := by cases b <;> rfl

/-! ## The plain statement -/

section
variable (s : State)
/-- The stack argument at `sp + k`. -/
def stk (k : Word) : Word := loadVal .ld s.mem (regN s 2 + k)
def biasP : Word := loadVal .ld s.mem (regN s 2)
def oshP : Word := stk s 8#64
def outP : Word := stk s 16#64
/-- The input shape's `dims[1..3]` and the filter's `dims[0]`. -/
def H : Nat := (r32 s.mem (regN s 13 + 8#64)).toNat
def W : Nat := (r32 s.mem (regN s 13 + 12#64)).toNat
def D : Nat := (r32 s.mem (regN s 13 + 16#64)).toNat
def OD : Nat := (r32 s.mem (regN s 15 + 4#64)).toNat
end

/-- `[a, a + m)` misses `[o, o + n)`, neither wrapping. -/
def Disj (o : Word) (n : Nat) (a : Word) (m : Nat) : Prop :=
  a.toNat + m ≤ o.toNat ∨ o.toNat + n ≤ a.toNat

/-- What `nc_conv_guard` returning nonzero means. Registers: `a0` params, `a1` mult, `a2` shift,
    `a3` input shape, `a4` input, `a5` filter shape, `a6` filter; stack: bias, output shape,
    output. -/
structure Spec (s : State) : Prop where
  aligned : (regN s 10).toNat % 4 = 0 ∧ (regN s 11).toNat % 4 = 0 ∧ (regN s 12).toNat % 4 = 0 ∧
    (regN s 13).toNat % 4 = 0 ∧ (regN s 15).toNat % 4 = 0 ∧ (biasP s).toNat % 4 = 0 ∧
    (oshP s).toNat % 4 = 0
  shapes : r32 s.mem (regN s 13 + 4#64) = 1 ∧ r32 s.mem (regN s 15 + 8#64) = 1 ∧
    r32 s.mem (regN s 15 + 12#64) = 1 ∧
    r32 s.mem (regN s 15 + 16#64) = r32 s.mem (regN s 13 + 16#64) ∧
    r32 s.mem (oshP s + 4#64) = 1 ∧
    r32 s.mem (oshP s + 8#64) = r32 s.mem (regN s 13 + 8#64) ∧
    r32 s.mem (oshP s + 12#64) = r32 s.mem (regN s 13 + 12#64) ∧
    r32 s.mem (oshP s + 16#64) = r32 s.mem (regN s 15 + 4#64)
  params : r16 s.mem (regN s 10 + 10#64) = 1 ∧ r16 s.mem (regN s 10 + 12#64) = 1 ∧
    r16 s.mem (regN s 10 + 2#64) = 0 ∧ r16 s.mem (regN s 10 + 4#64) = 0 ∧
    r32 s.mem (regN s 10 + 20#64) = 128
  bounds : 1 ≤ H s ∧ H s ≤ 128 ∧ 1 ≤ W s ∧ W s ≤ 128 ∧ 1 ≤ D s ∧ D s ≤ 256 ∧ D s % 8 = 0 ∧
    1 ≤ OD s ∧ OD s ≤ 256 ∧ OD s % 2 = 0
  disjoint :
    Disj (outP s) (H s * W s * OD s) (regN s 14) (H s * W s * D s) ∧
    Disj (outP s) (H s * W s * OD s) (regN s 16) (D s * OD s) ∧
    (biasP s = 0 ∨ Disj (outP s) (H s * W s * OD s) (biasP s) (4 * OD s)) ∧
    Disj (outP s) (H s * W s * OD s) (regN s 11) (4 * OD s) ∧
    Disj (outP s) (H s * W s * OD s) (regN s 12) (4 * OD s)

theorem mod4 (x : Word) (h : x &&& 3#64 = 0#64) : x.toNat % 4 = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at this
  have e : (3#64).toNat = 2 ^ 2 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod] at this
  simpa using this

/-- The code's disjointness, in words, as `Disj` when the lengths are the products. -/
theorem disj_of (o a m n : Word) (M N : Nat) (hm : m.toNat = M) (hn : n.toNat = N)
    (h : (a.ult o = true ∧ (o - a).ult m = false) ∨ (a.ult o = false ∧ (a - o).ult n = false)) :
    Disj o N a M := by
  unfold Disj
  have := a.isLt; have := o.isLt
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    simp only [BitVec.ult_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt,
      BitVec.toNat_sub] at h1 h2
    have : (2 ^ 64 - a.toNat + o.toNat) % 2 ^ 64 = o.toNat - a.toNat := by omega
    omega
  · right
    simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt,
      BitVec.toNat_sub] at h1 h2
    have : (2 ^ 64 - o.toNat + a.toNat) % 2 ^ 64 = a.toNat - o.toNat := by omega
    omega

theorem toNat_mul2 (x y : BitVec 32) (hx : x.toNat ≤ 256) (hy : y.toNat ≤ 256) :
    (x.setWidth 64 * y.setWidth 64).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul hx hy) (by decide))

theorem toNat_mul3 (x y z : BitVec 32) (hx : x.toNat ≤ 256) (hy : y.toNat ≤ 256)
    (hz : z.toNat ≤ 256) :
    (x.setWidth 64 * y.setWidth 64 * z.setWidth 64).toNat = x.toNat * y.toNat * z.toNat := by
  rw [BitVec.toNat_mul, toNat_mul2 x y hx hy, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (a := z.toNat) (by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz) (by decide))

theorem toNat_mul4 (x : BitVec 32) (hx : x.toNat ≤ 256) :
    (4#64 * x.setWidth 64).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := x.toNat) (by omega)]
  exact Nat.mod_eq_of_lt (by simp; omega)

set_option maxHeartbeats 0 in
theorem spec_of_guard (s : State) (hg : Guard s) : Spec s := by
  obtain ⟨ha, hk⟩ := hg
  rw [al_eq] at ha; rw [ok_eq] at hk
  simp only [okTm, alTm, Tm.B, Tm.eval, V.B, V.W, V.M, entryEnv, lw_eq, lwu_eq, lhu_eq, evalR,
    evalBr, evalRW, evalSh, bool64_eq, w32, mulhu_sx, srl32_sx, srl30_sx] at ha hk
  have hb : (1#32 ≤ r32 s.mem (regN s 13 + 8#64) ∧ r32 s.mem (regN s 13 + 8#64) ≤ 128#32 ∧ 1#32 ≤ r32 s.mem (regN s 13 + 12#64) ∧ r32 s.mem (regN s 13 + 12#64) ≤ 128#32 ∧
      1#32 ≤ r32 s.mem (regN s 13 + 16#64) ∧ r32 s.mem (regN s 13 + 16#64) ≤ 256#32 ∧ r32 s.mem (regN s 13 + 16#64) &&& 7#32 = 0#32 ∧
      1#32 ≤ r32 s.mem (regN s 15 + 4#64) ∧ r32 s.mem (regN s 15 + 4#64) ≤ 256#32 ∧ r32 s.mem (regN s 15 + 4#64) &&& 1#32 = 0#32) := by
    bv_decide
  have hal : regN s 10 &&& 3#64 = 0#64 ∧ regN s 11 &&& 3#64 = 0#64 ∧ regN s 12 &&& 3#64 = 0#64 ∧
      regN s 13 &&& 3#64 = 0#64 ∧ regN s 15 &&& 3#64 = 0#64 ∧ loadVal LdOp.ld s.mem (regN s 2) &&& 3#64 = 0#64 ∧
      loadVal LdOp.ld s.mem (regN s 2 + 8#64) &&& 3#64 = 0#64 := by
    bv_decide
  have hsh : r32 s.mem (regN s 13 + 4#64) = 1 ∧ r32 s.mem (regN s 15 + 8#64) = 1 ∧
      r32 s.mem (regN s 15 + 12#64) = 1 ∧ r32 s.mem (regN s 15 + 16#64) = r32 s.mem (regN s 13 + 16#64) ∧
      r32 s.mem (loadVal LdOp.ld s.mem (regN s 2 + 8#64) + 4#64) = 1 ∧ r32 s.mem (loadVal LdOp.ld s.mem (regN s 2 + 8#64) + 8#64) = r32 s.mem (regN s 13 + 8#64) ∧
      r32 s.mem (loadVal LdOp.ld s.mem (regN s 2 + 8#64) + 12#64) = r32 s.mem (regN s 13 + 12#64) ∧ r32 s.mem (loadVal LdOp.ld s.mem (regN s 2 + 8#64) + 16#64) = r32 s.mem (regN s 15 + 4#64) := by
    bv_decide
  have hpr : r16 s.mem (regN s 10 + 10#64) = 1 ∧ r16 s.mem (regN s 10 + 12#64) = 1 ∧
      r16 s.mem (regN s 10 + 2#64) = 0 ∧ r16 s.mem (regN s 10 + 4#64) = 0 ∧
      r32 s.mem (regN s 10 + 20#64) = 128 := by
    bv_decide
  have hdj : (((regN s 14).ult (loadVal LdOp.ld s.mem (regN s 2 + 16#64)) = true ∧ ((loadVal LdOp.ld s.mem (regN s 2 + 16#64)) - (regN s 14)).ult (BitVec.setWidth 64 (r32 s.mem (regN s 13 + 12#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 13 + 8#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 13 + 16#64))) = false) ∨ ((regN s 14).ult (loadVal LdOp.ld s.mem (regN s 2 + 16#64)) = false ∧ ((regN s 14) - (loadVal LdOp.ld s.mem (regN s 2 + 16#64))).ult (BitVec.setWidth 64 (r32 s.mem (regN s 13 + 12#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 13 + 8#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 15 + 4#64))) = false)) ∧
      (((regN s 16).ult (loadVal LdOp.ld s.mem (regN s 2 + 16#64)) = true ∧ ((loadVal LdOp.ld s.mem (regN s 2 + 16#64)) - (regN s 16)).ult (BitVec.setWidth 64 (r32 s.mem (regN s 15 + 4#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 13 + 16#64))) = false) ∨ ((regN s 16).ult (loadVal LdOp.ld s.mem (regN s 2 + 16#64)) = false ∧ ((regN s 16) - (loadVal LdOp.ld s.mem (regN s 2 + 16#64))).ult (BitVec.setWidth 64 (r32 s.mem (regN s 13 + 12#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 13 + 8#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 15 + 4#64))) = false)) ∧
      (loadVal LdOp.ld s.mem (regN s 2) = 0#64 ∨ (((loadVal LdOp.ld s.mem (regN s 2)).ult (loadVal LdOp.ld s.mem (regN s 2 + 16#64)) = true ∧ ((loadVal LdOp.ld s.mem (regN s 2 + 16#64)) - (loadVal LdOp.ld s.mem (regN s 2))).ult (4#64 * BitVec.setWidth 64 (r32 s.mem (regN s 15 + 4#64))) = false) ∨ ((loadVal LdOp.ld s.mem (regN s 2)).ult (loadVal LdOp.ld s.mem (regN s 2 + 16#64)) = false ∧ ((loadVal LdOp.ld s.mem (regN s 2)) - (loadVal LdOp.ld s.mem (regN s 2 + 16#64))).ult (BitVec.setWidth 64 (r32 s.mem (regN s 13 + 12#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 13 + 8#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 15 + 4#64))) = false))) ∧
      (((regN s 11).ult (loadVal LdOp.ld s.mem (regN s 2 + 16#64)) = true ∧ ((loadVal LdOp.ld s.mem (regN s 2 + 16#64)) - (regN s 11)).ult (4#64 * BitVec.setWidth 64 (r32 s.mem (regN s 15 + 4#64))) = false) ∨ ((regN s 11).ult (loadVal LdOp.ld s.mem (regN s 2 + 16#64)) = false ∧ ((regN s 11) - (loadVal LdOp.ld s.mem (regN s 2 + 16#64))).ult (BitVec.setWidth 64 (r32 s.mem (regN s 13 + 12#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 13 + 8#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 15 + 4#64))) = false)) ∧ (((regN s 12).ult (loadVal LdOp.ld s.mem (regN s 2 + 16#64)) = true ∧ ((loadVal LdOp.ld s.mem (regN s 2 + 16#64)) - (regN s 12)).ult (4#64 * BitVec.setWidth 64 (r32 s.mem (regN s 15 + 4#64))) = false) ∨ ((regN s 12).ult (loadVal LdOp.ld s.mem (regN s 2 + 16#64)) = false ∧ ((regN s 12) - (loadVal LdOp.ld s.mem (regN s 2 + 16#64))).ult (BitVec.setWidth 64 (r32 s.mem (regN s 13 + 12#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 13 + 8#64)) * BitVec.setWidth 64 (r32 s.mem (regN s 15 + 4#64))) = false)) := by
    bv_decide
  obtain ⟨h1, h2, w1, w2, d1, d2, d8, o1, o2, o3⟩ := hb
  simp only [BitVec.le_def] at h1 h2 w1 w2 d1 d2 o1 o2
  have hd8 : (r32 s.mem (regN s 13 + 16#64)).toNat % 8 = 0 := by
    have := congrArg BitVec.toNat d8
    rw [BitVec.toNat_and, show (7#32).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  have ho2 : (r32 s.mem (regN s 15 + 4#64)).toNat % 2 = 0 := by
    have := congrArg BitVec.toNat o3
    rw [BitVec.toNat_and, show (1#32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  simp only [BitVec.toNat_ofNat] at h1 h2 w1 w2 d1 d2 o1 o2
  have pn := toNat_mul3 (r32 s.mem (regN s 13 + 12#64)) (r32 s.mem (regN s 13 + 8#64)) (r32 s.mem (regN s 15 + 4#64)) (by omega) (by omega) (by omega)
  have pi := toNat_mul3 (r32 s.mem (regN s 13 + 12#64)) (r32 s.mem (regN s 13 + 8#64)) (r32 s.mem (regN s 13 + 16#64)) (by omega) (by omega) (by omega)
  have pf := toNat_mul2 (r32 s.mem (regN s 15 + 4#64)) (r32 s.mem (regN s 13 + 16#64)) (by omega) (by omega)
  have p4 := toNat_mul4 (r32 s.mem (regN s 15 + 4#64)) (by omega)
  obtain ⟨dI, dF, dB, dM, dS⟩ := hdj
  obtain ⟨a0, a1, a2, a3, a5, ab, ao⟩ := hal
  refine ⟨⟨mod4 _ a0, mod4 _ a1, mod4 _ a2, mod4 _ a3, mod4 _ a5, mod4 _ ab, mod4 _ ao⟩,
    hsh, hpr, ⟨h1, h2, w1, w2, d1, d2, hd8, o1, o2, ho2⟩, ?_⟩
  simp only [H, W, D, OD, outP, biasP, stk]
  refine ⟨disj_of _ _ _ _ _ _ (by rw [pi, Nat.mul_comm (r32 s.mem (regN s 13 + 12#64)).toNat]) (by rw [pn, Nat.mul_comm (r32 s.mem (regN s 13 + 12#64)).toNat]) dI,
    disj_of _ _ _ _ _ _ (by rw [pf, Nat.mul_comm]) (by rw [pn, Nat.mul_comm (r32 s.mem (regN s 13 + 12#64)).toNat]) dF, ?_,
    disj_of _ _ _ _ _ _ p4 (by rw [pn, Nat.mul_comm (r32 s.mem (regN s 13 + 12#64)).toNat]) dM, disj_of _ _ _ _ _ _ p4 (by rw [pn, Nat.mul_comm (r32 s.mem (regN s 13 + 12#64)).toNat]) dS⟩
  rcases dB with hz | dB
  · exact Or.inl hz
  · exact Or.inr (disj_of _ _ _ _ _ _ p4 (by rw [pn, Nat.mul_comm (r32 s.mem (regN s 13 + 12#64)).toNat]) dB)

/-- The guarded dimensions satisfy the candidate prelude’s signed block-count arithmetic. -/
theorem prelude_dimensions {s : State} (guard : Guard s) :
    let depth := r32 s.mem (Rel.regN s 13 + 16#64)
    let channels := r32 s.mem (Rel.regN s 15 + 4#64)
    let blocks := (depth + ((depth.sshiftRight 31) >>> 29)).sshiftRight 3
    channels &&& 1 = 0 ∧ depth.signExtend 64 = depth.zeroExtend 64 ∧
      depth = 8 * blocks ∧ blocks ≠ 0 ∧ blocks ≤ 32 := by
  dsimp only
  generalize hd : r32 s.mem (Rel.regN s 13 + 16#64) = depth
  generalize ho : r32 s.mem (Rel.regN s 15 + 4#64) = channels
  have bounds := (spec_of_guard s guard).bounds
  rw [D, OD, hd, ho] at bounds
  obtain ⟨_, _, _, _, lo, hi, div8, _, _, div2⟩ := bounds
  have low : 8 ≤ depth := by
    change 8 ≤ depth.toNat
    omega
  have high : depth ≤ 256 := hi
  have mask (w : BitVec 32) (n : Nat) (hn : n < 32) (hm : w.toNat % 2 ^ n = 0) :
      w &&& BitVec.ofNat 32 (2 ^ n - 1) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (i := n) (j := 32) (by omega)
      omega), Nat.and_two_pow_sub_one_eq_mod]
    exact hm
  refine ⟨mask channels 1 (by decide) div2, ?_, ?_⟩
  · bv_decide
  have div := mask depth 3 (by decide) div8
  change depth &&& 7 = 0 at div
  have sign : depth.msb = false := by bv_decide
  have top : depth >>> 31 = 0 := by bv_decide
  simp only [BitVec.sshiftRight_eq_of_msb_false sign, top]
  bv_decide

/-- The candidate has at least one channel-pair and pixel iteration. -/
theorem candidate_rank_bound_nonzero (channels height width : Word)
    (cl : 2 ≤ channels) (ch : channels ≤ 256)
    (hl : 1 ≤ height) (hh : height ≤ 128) (wl : 1 ≤ width) (wh : width ≤ 128) :
    evalRW .srlw channels 1 * evalRW .mulw width height ≠ 0 := by
  let pairs := evalRW .srlw channels 1
  let pixels := evalRW .mulw width height
  change pairs * pixels ≠ 0
  have hPairs : 1 ≤ pairs ∧ pairs ≤ 128 := by
    dsimp [pairs, evalRW, w32, sext32]
    bv_decide
  have hPixels : 1 ≤ pixels ∧ pixels ≤ 16384 := by
    dsimp [pixels, evalRW, w32, sext32]
    bv_decide
  have bound : pairs.toNat * pixels.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hPairs.2 hPixels.2) (by decide)
  intro zero
  have eq := congrArg BitVec.toNat zero
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt bound] at eq
  exact (Nat.ne_of_gt (Nat.mul_pos hPairs.1 hPixels.1)) eq

/-- Read a requant shift after a segment that preserves the shift array. -/
theorem ShiftData.load_after_frame {m m' : Word → Byte} {base : Word} {channels : Nat}
    (data : ShiftData m base channels)
    (frame : ∀ i, i < channels → ∀ j, j < 4 →
      m' (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
        m (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j)) :
    ∀ i, i < channels →
      let shift := loadVal .lw m' (base + BitVec.ofNat 64 (4 * i))
      (-31 : Int) ≤ shift.toInt ∧ shift.toInt ≤ 31 := by
  intro i hi
  have read : r32 m' (base + BitVec.ofNat 64 (4 * i)) =
      r32 m (base + BitVec.ofNat 64 (4 * i)) := by
    unfold r32
    rw [Machine.readLE_congr (frame i hi)]
  simp only [lw_eq, read, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
  exact data i hi

end Person.ConvGuard
