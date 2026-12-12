import Std.Tactic.BVDecide
import NoCompiler.ISA.RV64.Rel.LoweredSound
import NoCompiler.Rel.Checker.Gen.Progress
open NoCompiler.ISA.RV64

/-!
# RV64 progress conditions (`Gen.Progress`)

When does an RV64 instruction have a step (`Step c Perm.top`)? When it decodes, is not `ecall` or
`unimp`, its effective address is aligned to its width (loads, stores), and its jump target is
4-aligned (`jal`, `jalr`, a taken branch). `need` states this as terms over the symbolic state;
`progress` proves that, where they hold, the machine steps. With `Gen.exploreP_run` this gives
the existence of a loop-free run (a hot patch reaching its fallback).
-/
namespace NoCompiler.ISA.RV64.Rel.Lowered
open NoCompiler.Rel

open NoCompiler.Machine

/-- `a` is a multiple of `n` (a power of two up to 8), as a condition. -/
def alignT (a : Tm) (n : Nat) : Tm := .br .beq (.rop .and a (.lit (BitVec.ofNat 64 (n - 1)))) (.lit 0)

/-- The conditions under which instruction `i` at `pc` has a step. -/
def needI (i : Instr) (pc : Word) (σ : Side) : List Tm :=
  match i with
  | .load op _ rs1 off =>
    [alignT (.rop .add (Gen.get σ rs1.val) (.lit (off.signExtend 64))) op.width]
  | .store op rs1 _ off =>
    [alignT (.rop .add (Gen.get σ rs1.val) (.lit (off.signExtend 64))) op.width]
  | .jal _ off => [.blit (decide (aligned (pc + off.signExtend 64) 4))]
  | .jalr _ rs1 off => [alignT (.rop .add (Gen.get σ rs1.val) (.lit (off.signExtend 64))) 4]
  | .branch _ _ _ off => [.blit (decide (aligned (pc + off.signExtend 64) 4))]
  | .ecall | .unimp => [.blit false]
  | _ => []

/-- The conditions under which the instruction of the image at `pc` has a step. -/
def need (c : Code) (pc : Word) (σ : Side) : List Tm :=
  match c.instr pc with
  | none => [.blit false]
  | some i => needI i pc σ

theorem aligned_of_and {a : Word} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (h : (a &&& BitVec.ofNat 64 (n - 1)) = 0) : aligned a n := by
  unfold aligned
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at e
  rcases hn with rfl | rfl | rfl | rfl
  · exact Nat.mod_one _
  · have := Nat.and_two_pow_sub_one_eq_mod a.toNat 1; simp_all
  · have := Nat.and_two_pow_sub_one_eq_mod a.toNat 2; simp_all
  · have := Nat.and_two_pow_sub_one_eq_mod a.toNat 3; simp_all

theorem alignT_B {ρ : Env} {a : Tm} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (h : (alignT a n).B ρ = true) : aligned (a.W ρ) n := by
  apply aligned_of_and hn
  simpa [alignT, evalBr, evalR] using h

/-- `jalr` clears bit 0 of an aligned target: the same target. -/
theorem aligned_and_not1 {x : Word} (h : aligned x 4) : aligned (x &&& ~~~1#64) 4 := by
  have h3 : x &&& 3#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    unfold aligned at h
    rw [BitVec.toNat_and]
    have := Nat.and_two_pow_sub_one_eq_mod x.toNat 2
    simp_all
  have : x &&& ~~~1#64 = x := by bv_decide
  rw [this]; exact h

theorem LdOp.width_cases (op : LdOp) : op.width = 1 ∨ op.width = 2 ∨ op.width = 4 ∨ op.width = 8 := by
  cases op <;> simp [LdOp.width]

theorem StOp.width_cases (op : StOp) : op.width = 1 ∨ op.width = 2 ∨ op.width = 4 ∨ op.width = 8 := by
  cases op <;> simp [StOp.width]

theorem top_canRead (a : Word) (n : Nat) : Perm.top.canRead a n :=
  fun _ _ => Machine.Perm.readable_of_writable (Machine.Perm.top_writable _)

theorem top_canWrite (a : Word) (n : Nat) : Perm.top.canWrite a n :=
  fun _ _ => Machine.Perm.top_writable _

theorem instrOk_top (i : Instr) (s : State) (hsys : i ≠ .ecall) : InstrOk Perm.top i s := by
  cases i <;> first | exact top_canRead _ _ | exact top_canWrite _ _ | exact absurd rfl hsys | trivial

theorem exec_some {ρ : Env} {σ : Side} {s : State} {i : Instr} {p : Word} (hpc : s.pc = p)
    (hreg : ∀ r : Reg, s.reg r = (Gen.get σ r.val).W ρ)
    (hneed : ∀ t ∈ needI i p σ, t.B ρ = true) : ∃ s', exec i s = some s' := by
  apply Option.isSome_iff_exists.mp
  cases i with
  | load op rd rs1 off =>
    have h := alignT_B (LdOp.width_cases op) (hneed _ (List.mem_singleton_self _))
    simp only [Tm.W_rop, Tm.W_lit, evalR, ← hreg] at h
    simp [exec, ea, h]
  | store op rs1 rs2 off =>
    have h := alignT_B (StOp.width_cases op) (hneed _ (List.mem_singleton_self _))
    simp only [Tm.W_rop, Tm.W_lit, evalR, ← hreg] at h
    simp [exec, ea, h]
  | jal rd off =>
    have ha := of_decide_eq_true (hneed _ (List.mem_singleton_self _))
    simp [exec, jumpTo, hpc, ha]
  | jalr rd rs1 off =>
    have h := alignT_B (by decide) (hneed _ (List.mem_singleton_self _))
    simp only [Tm.W_rop, Tm.W_lit, evalR, ← hreg] at h
    have h' := aligned_and_not1 h
    simp [exec, jumpTo]; simpa using h'
  | branch op rs1 rs2 off =>
    have ha := of_decide_eq_true (hneed _ (List.mem_singleton_self _))
    by_cases hb : evalBr op (s.reg rs1) (s.reg rs2) = true
    · simp [exec, jumpTo, hpc, ha, hb]
    · simp [exec, hb]
  | ecall => exact absurd (hneed _ (List.mem_singleton_self _)) (by simp)
  | unimp => exact absurd (hneed _ (List.mem_singleton_self _)) (by simp)
  | lui | auipc | iop | addiw | shift | shiftw | rop | rwop | uop => simp [exec]

/-- **Progress.** Where `need` holds, an RV64 state represented by a symbolic one steps. -/
theorem progress : Gen.Progress mach isa need := by
  intro c ρ σ s p hr hp hneed
  have hpc : NoCompiler.ISA.RV64.State.pc s = p := by have := hr.1; rw [hp] at this; exact this
  have hlive : NoCompiler.ISA.RV64.State.exit s = none := hr.2.1
  have hreg : ∀ r : Reg, NoCompiler.ISA.RV64.State.reg s r = (Gen.get σ r.val).W ρ := fun r => by
    have := hr.2.2.1 r.val r.isLt
    simpa [mach, regN, r.isLt] using this
  cases hi : c.instr p with
  | none =>
    have := hneed (.blit false) (by unfold need; rw [hi]; exact List.mem_singleton_self _)
    simp at this
  | some i =>
    have hn : ∀ t ∈ needI i p σ, t.B ρ = true := fun t ht =>
      hneed t (by unfold need; rw [hi]; exact ht)
    obtain ⟨s', hx⟩ := exec_some (s := (s : State)) hpc hreg hn
    have hne : i ≠ .ecall := by
      rintro rfl; have := hn (.blit false) (List.mem_singleton_self _); simp at this
    exact ⟨s', .exec hlive (hpc ▸ hi) (instrOk_top i s hne) hx⟩

end NoCompiler.ISA.RV64.Rel.Lowered
