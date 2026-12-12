import NoCompiler.Rel.Summary.SumJump
import NoCompiler.Rel.Symbolic.Arithmetic.NormSound

/-!
What a jump's result is in terms of the head: its pinned variables (`pinOk`, checked by `dec` on
the end's path) and its memory (stores into the stack frame over a head memory, `stackSt`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler.ISA.RV64.Rel.Gen

section
variable (J : SumSpec)

/-- Each listed variable of the jump's head is pinned, on path `P`, to the given head term. -/
def SumSpec.pinOk (dec : Path → Tm → Option Bool) (oA : Rel.Side) (P : Path) (tg : List (Nat × Tm)) : Bool :=
  tg.all fun q => match pin J.C [] oA oA q.1 with
    | some s => eqUnder dec 4 P s q.2
    | none => false

theorem SumSpec.pinOk_w {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {oA : Rel.Side} {P : Path}
    {tg : List (Nat × Tm)} (h : J.pinOk dec oA P tg = true) {ρ : Env} (hP : P.Holds ρ) :
    ∀ q ∈ tg, (J.bEnv oA ρ).w q.1 = q.2.W ρ := by
  intro q hq
  have := List.all_eq_true.1 h q hq
  simp only [SumSpec.bEnv, Env.cutUsing]
  revert this
  cases hθ : pin J.C [] oA oA q.1 with
  | none => intro h; cases h
  | some s => intro h; exact eqUnder_sound hdec 4 P s q.2 h hP

end

/-- A memory term that only stores into `[sp, sp + zh)` over memory variable `j`. -/
def stackSt (zh : Nat) : Tm → Option Nat
  | .mvar j => some j
  | .st w m (.rop .add (.var 2) (.lit k)) _ => if k.toNat + w ≤ zh then stackSt zh m else none
  | _ => none

/-- A checked stack prefix leaves both lower memory and higher stack slots intact. -/
theorem stackSt_M_outside {zh : Nat} {ρ : Env} {x : Word}
    (hx : x.toNat < (ρ.w 2).toNat ∨ (ρ.w 2).toNat + zh ≤ x.toNat)
    (hz : (ρ.w 2).toNat + zh < 2 ^ 64) : ∀ {t : Tm} {j : Nat}, stackSt zh t = some j → t.M ρ x = ρ.m j x := by
  intro t
  induction t with
  | mvar i => intro j h; simp only [stackSt, Option.some.injEq] at h; subst h; rfl
  | st w m a v ihm iha ihv =>
    intro j h
    match a, h with
    | .rop .add (.var 2) (.lit k), h =>
      simp only [stackSt] at h
      split at h
      · rename_i hk
        rw [Tm.M_st]
        rw [Machine.writeLE_other]
        · exact ihm h
        · simp only [Tm.W, Tm.eval, evalR, V.W_w]
          rw [BitVec.toNat_sub, BitVec.toNat_add]
          have := x.isLt; have := k.isLt
          have e1 : ((ρ.w 2).toNat + k.toNat) % 2 ^ 64 = (ρ.w 2).toNat + k.toNat := Nat.mod_eq_of_lt (by omega)
          rw [e1]
          rcases hx with hx | hx
          · rw [Nat.mod_eq_of_lt (by omega)]
            omega
          · have e : 2 ^ 64 - ((ρ.w 2).toNat + k.toNat) + x.toNat =
                2 ^ 64 + (x.toNat - ((ρ.w 2).toNat + k.toNat)) := by omega
            rw [e, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega)]
            omega
      · cases h
  | _ => intro j h; simp [stackSt] at h

theorem stackSt_M {zh : Nat} {ρ : Env} {x : Word} (hx : x.toNat < (ρ.w 2).toNat)
    (hz : (ρ.w 2).toNat + zh < 2 ^ 64) {t : Tm} {j : Nat}
    (checked : stackSt zh t = some j) : t.M ρ x = ρ.m j x :=
  stackSt_M_outside (Or.inl hx) hz checked

/-- The jump's memory `j` is the head's memory `j` with stores into `[sp, sp + zh)` only. -/
def SumSpec.memOk (J : SumSpec) (oA : Rel.Side) (zh j : Nat) : Bool :=
  match J.C.memories oA oA j with
  | some t => stackSt zh t == some j
  | none => true

theorem SumSpec.memOk_m_outside {J : SumSpec} {oA : Rel.Side} {zh j : Nat} (h : J.memOk oA zh j = true)
    {ρ : Env} {x : Word} (hx : x.toNat < (ρ.w 2).toNat ∨ (ρ.w 2).toNat + zh ≤ x.toNat) (hz : (ρ.w 2).toNat + zh < 2 ^ 64) :
    (J.bEnv oA ρ).m j x = ρ.m j x := by
  simp only [SumSpec.bEnv, Env.cutUsing]
  unfold SumSpec.memOk at h
  split at h
  · rename_i t ht; rw [ht]; exact stackSt_M_outside hx hz (by simpa using h)
  · rename_i ht; rw [ht]

theorem SumSpec.memOk_m {J : SumSpec} {oA : Rel.Side} {zh j : Nat} (h : J.memOk oA zh j = true)
    {ρ : Env} {x : Word} (hx : x.toNat < (ρ.w 2).toNat) (hz : (ρ.w 2).toNat + zh < 2 ^ 64) :
    (J.bEnv oA ρ).m j x = ρ.m j x :=
  SumSpec.memOk_m_outside h (Or.inl hx) hz

end NoCompiler.Rel.Reorder
