import NoCompiler.Rel.Symbolic.Term
import Std.Tactic.BVDecide

/-!
# Terms for `bv_decide`

The lemmas `bv_equiv`'s goals are proved with (`Rel/Symbolic/Arithmetic/BvEquiv.lean`), for any
machine over `Tm`: the machine's shifts by `toNat % 64` as shifts by a bit-vector amount, `iteW` /
`iteB`, and `Tm.W` / `Tm.B` by constructor.
-/
namespace NoCompiler.ISA.RV64.Rel.Bv
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel

/-! ## Shifts by a register, for `bv_decide` -/

theorem sll_bv (x y : Word) : x <<< (y.toNat % 64) = x <<< (y &&& 63#64) := by
  rw [BitVec.shiftLeft_eq']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 6).symm

theorem srl_bv (x y : Word) : x >>> (y.toNat % 64) = x >>> (y &&& 63#64) := by
  rw [BitVec.ushiftRight_eq']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 6).symm

theorem sra_bv (x y : Word) : x.sshiftRight (y.toNat % 64) = x.sshiftRight' (y &&& 63#64) := by
  rw [BitVec.sshiftRight']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 6).symm

theorem sll32_bv (x y : BitVec 32) : x <<< (y.toNat % 32) = x <<< (y &&& 31#32) := by
  rw [BitVec.shiftLeft_eq']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 5).symm

theorem srl32_bv (x y : BitVec 32) : x >>> (y.toNat % 32) = x >>> (y &&& 31#32) := by
  rw [BitVec.ushiftRight_eq']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 5).symm

theorem sra32_bv (x y : BitVec 32) : x.sshiftRight (y.toNat % 32) = x.sshiftRight' (y &&& 31#32) := by
  rw [BitVec.sshiftRight']; congr 1
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 5).symm

theorem and63 (y : BitVec 64) : (y &&& 63#64).toNat = y.toNat % 64 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod y.toNat 6
theorem neg63 (y : BitVec 64) : ((0#64 - y) &&& 63#64).toNat = (64 - y.toNat % 64) % 64 := by
  rw [and63, BitVec.toNat_sub]; have := y.isLt; simp only [BitVec.toNat_ofNat]; omega
theorem and31 (y : BitVec 32) : (y &&& 31#32).toNat = y.toNat % 32 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod y.toNat 5
theorem neg31 (y : BitVec 32) : ((0#32 - y) &&& 31#32).toNat = (32 - y.toNat % 32) % 32 := by
  rw [and31, BitVec.toNat_sub]; have := y.isLt; simp only [BitVec.toNat_ofNat]; omega

theorem srl_zero_bv {w : Nat} (x : BitVec w) : x >>> w = 0#w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt x.isLt

theorem ror_bv (x y : BitVec 64) :
    x.rotateRight (y.toNat % 64) = (x >>> (y &&& 63#64)) ||| (x <<< ((0#64 - y) &&& 63#64)) := by
  rw [BitVec.rotateRight_def, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', and63, neg63, Nat.mod_mod]
  by_cases hk : y.toNat % 64 = 0
  · rw [hk]; simp
  · rw [Nat.mod_eq_of_lt (show 64 - y.toNat % 64 < 64 by omega)]

theorem rol_bv (x y : BitVec 64) :
    x.rotateLeft (y.toNat % 64) = (x <<< (y &&& 63#64)) ||| (x >>> ((0#64 - y) &&& 63#64)) := by
  rw [BitVec.rotateLeft_def, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', and63, neg63, Nat.mod_mod]
  by_cases hk : y.toNat % 64 = 0
  · rw [hk]; simp [srl_zero_bv]
  · rw [Nat.mod_eq_of_lt (show 64 - y.toNat % 64 < 64 by omega)]

theorem ror32_bv (x y : BitVec 32) :
    x.rotateRight (y.toNat % 32) = (x >>> (y &&& 31#32)) ||| (x <<< ((0#32 - y) &&& 31#32)) := by
  rw [BitVec.rotateRight_def, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', and31, neg31, Nat.mod_mod]
  by_cases hk : y.toNat % 32 = 0
  · rw [hk]; simp
  · rw [Nat.mod_eq_of_lt (show 32 - y.toNat % 32 < 32 by omega)]

theorem rol32_bv (x y : BitVec 32) :
    x.rotateLeft (y.toNat % 32) = (x <<< (y &&& 31#32)) ||| (x >>> ((0#32 - y) &&& 31#32)) := by
  rw [BitVec.rotateLeft_def, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', and31, neg31, Nat.mod_mod]
  by_cases hk : y.toNat % 32 = 0
  · rw [hk]; simp [srl_zero_bv]
  · rw [Nat.mod_eq_of_lt (show 32 - y.toNat % 32 < 32 by omega)]

/-! ## Terms as explicit bit-vector expressions

relcheck writes each explored term as the expression `Tm.eval` computes, and the kernel checks the
two agree by `show` (definitional unfolding). A conditional term is `iteW`/`iteB` there, which
`iteW_eq`/`iteB_eq` turn into `if` for `bv_decide`. -/

def iteW (c : Bool) (a b : Word) : Word := V.W (if c then .w a else .w b)
def iteB (c : Bool) (a b : Bool) : Bool := V.B (if c then .b a else .b b)

theorem iteW_eq (c : Bool) (a b : Word) : iteW c a b = if c then a else b := by
  cases c <;> rfl
theorem iteB_eq (c : Bool) (a b : Bool) : iteB c a b = if c then a else b := by
  cases c <;> rfl

/-! ## `Tm.W`/`Tm.B` by constructor (for `simp`, bottom-up) -/

section
variable (ρ : Env)
theorem W_var (i : Nat) : (Tm.var i).W ρ = ρ.w i := rfl
theorem W_lit (w : Word) : (Tm.lit w).W ρ = w := rfl
theorem W_rop (op : ROp) (a b : Tm) : (Tm.rop op a b).W ρ = evalR op (a.W ρ) (b.W ρ) := rfl
theorem W_rwop (op : RWOp) (a b : Tm) : (Tm.rwop op a b).W ρ = evalRW op (a.W ρ) (b.W ρ) := rfl
theorem W_uop (op : UOp) (a : Tm) : (Tm.uop op a).W ρ = evalU op (a.W ρ) := rfl
theorem W_sh (op : ShOp) (a : Tm) (n : Nat) : (Tm.sh op a n).W ρ = evalSh op (a.W ρ) n := rfl
theorem W_shw (op : ShWOp) (a : Tm) (n : Nat) : (Tm.shw op a n).W ρ = evalShW op (a.W ρ) n := rfl
theorem W_b2w (c : Tm) : (Tm.b2w c).W ρ = bool64 (c.B ρ) := rfl
theorem B_blit (b : Bool) : (Tm.blit b).B ρ = b := rfl
theorem B_br (op : BrOp) (a b : Tm) : (Tm.br op a b).B ρ = evalBr op (a.W ρ) (b.W ρ) := rfl
theorem B_bnot (c : Tm) : (Tm.bnot c).B ρ = !(c.B ρ) := rfl
end

/-! ## `Tm.eval` by the primitive recursor

The kernel unfolds a structurally recursive definition through `brecOn`, which on a deep
concrete term costs far more than evaluating it (the kernel check of a `dsimp`/`show` on the
requantization paths ran out of 8 GB). `evp` is the same evaluation written with `Tm.rec`, which
the kernel unfolds by iota reduction alone; it gives the word, Boolean and memory value of every
term at once (conditionals by `cond`). -/

abbrev Val3 := Word × Bool × Mem

noncomputable def evp (ρ : Env) (t : Tm) : Val3 :=
  Tm.rec (motive := fun _ => Val3)
    (var := fun i => (ρ.w i, false, fun _ => 0))
    (hv := fun s r => (ρ.h s r, false, fun _ => 0))
    (lit := fun x => (x, false, fun _ => 0))
    (rop := fun op _ _ a b => (evalR op a.1 b.1, false, fun _ => 0))
    (rwop := fun op _ _ a b => (evalRW op a.1 b.1, false, fun _ => 0))
    (uop := fun op _ a => (evalU op a.1, false, fun _ => 0))
    (sh := fun op _ n a => (evalSh op a.1 n, false, fun _ => 0))
    (shw := fun op _ n a => (evalShW op a.1 n, false, fun _ => 0))
    (ld := fun op _ _ m a => (loadVal op m.2.2 a.1, false, fun _ => 0))
    (uf := fun k _ _ _ a b c => (ρ.u k a.1 b.1 c.1, false, fun _ => 0))
    (b2w := fun _ c => (bool64 c.2.1, false, fun _ => 0))
    (blit := fun b => (0, b, fun _ => 0))
    (br := fun op _ _ a b => (0, evalBr op a.1 b.1, fun _ => 0))
    (bnot := fun _ c => (0, !c.2.1, fun _ => 0))
    (ite := fun _ _ _ c a b => (bif c.2.1 then a.1 else b.1, bif c.2.1 then a.2.1 else b.2.1,
      bif c.2.1 then a.2.2 else b.2.2))
    (mvar := fun j => (0, false, ρ.m j))
    (st := fun w _ _ _ m a v => (0, false, writeLE m.2.2 a.1 v.1.toNat w))
    t

section
variable (ρ : Env)
theorem evp_var (i : Nat) : evp ρ (.var i) = (ρ.w i, false, fun _ => 0) := rfl
theorem evp_hv (x : Bool) (r : Nat) : evp ρ (.hv x r) = (ρ.h x r, false, fun _ => 0) := rfl
theorem evp_lit (x : Word) : evp ρ (.lit x) = (x, false, fun _ => 0) := rfl
theorem evp_rop (op : ROp) (a b : Tm) :
    evp ρ (.rop op a b) = (evalR op (evp ρ a).1 (evp ρ b).1, false, fun _ => 0) := rfl
theorem evp_rwop (op : RWOp) (a b : Tm) :
    evp ρ (.rwop op a b) = (evalRW op (evp ρ a).1 (evp ρ b).1, false, fun _ => 0) := rfl
theorem evp_uop (op : UOp) (a : Tm) : evp ρ (.uop op a) = (evalU op (evp ρ a).1, false, fun _ => 0) := rfl
theorem evp_sh (op : ShOp) (a : Tm) (n : Nat) :
    evp ρ (.sh op a n) = (evalSh op (evp ρ a).1 n, false, fun _ => 0) := rfl
theorem evp_shw (op : ShWOp) (a : Tm) (n : Nat) :
    evp ρ (.shw op a n) = (evalShW op (evp ρ a).1 n, false, fun _ => 0) := rfl
theorem evp_ld (op : LdOp) (m a : Tm) :
    evp ρ (.ld op m a) = (loadVal op (evp ρ m).2.2 (evp ρ a).1, false, fun _ => 0) := rfl
theorem evp_b2w (c : Tm) : evp ρ (.b2w c) = (bool64 (evp ρ c).2.1, false, fun _ => 0) := rfl
theorem evp_blit (b : Bool) : evp ρ (.blit b) = (0, b, fun _ => 0) := rfl
theorem evp_br (op : BrOp) (a b : Tm) :
    evp ρ (.br op a b) = (0, evalBr op (evp ρ a).1 (evp ρ b).1, fun _ => 0) := rfl
theorem evp_bnot (c : Tm) : evp ρ (.bnot c) = (0, !(evp ρ c).2.1, fun _ => 0) := rfl
theorem evp_ite (c a b : Tm) : evp ρ (.ite c a b) =
    (bif (evp ρ c).2.1 then (evp ρ a).1 else (evp ρ b).1,
     bif (evp ρ c).2.1 then (evp ρ a).2.1 else (evp ρ b).2.1,
     bif (evp ρ c).2.1 then (evp ρ a).2.2 else (evp ρ b).2.2) := rfl
theorem evp_mvar (j : Nat) : evp ρ (.mvar j) = (0, false, ρ.m j) := rfl
theorem evp_st (w : Nat) (m a v : Tm) :
    evp ρ (.st w m a v) = (0, false, writeLE (evp ρ m).2.2 (evp ρ a).1 (evp ρ v).1.toNat w) := rfl
theorem evp_uf (k : Nat) (a b c : Tm) :
    evp ρ (.uf k a b c) = (ρ.u k (evp ρ a).1 (evp ρ b).1 (evp ρ c).1, false, fun _ => 0) := rfl
end

theorem evp_spec (ρ : Env) (t : Tm) :
    (t.eval ρ).W = (evp ρ t).1 ∧ (t.eval ρ).B = (evp ρ t).2.1 ∧ (t.eval ρ).M = (evp ρ t).2.2 := by
  induction t with
  | ite c a b ihc iha ihb =>
    simp only [Tm.eval, evp_ite]
    rw [ihc.2.1]
    cases (evp ρ c).2.1
    · simpa using ihb
    · simpa using iha
  | _ =>
    simp only [Tm.eval, evp_var, evp_hv, evp_lit, evp_rop, evp_rwop, evp_uop, evp_sh, evp_shw, evp_ld,
      evp_b2w, evp_blit, evp_br, evp_bnot, evp_mvar, evp_st, evp_uf] at *
    simp_all [V.W, V.B, V.M]

theorem W_evp (ρ : Env) (t : Tm) : t.W ρ = (evp ρ t).1 := (evp_spec ρ t).1
theorem B_evp (ρ : Env) (t : Tm) : t.B ρ = (evp ρ t).2.1 := (evp_spec ρ t).2.1

end NoCompiler.ISA.RV64.Rel.Bv
