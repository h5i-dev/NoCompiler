import Person.Conv.FastPath.Left.Finish
import Person.Requant.ContractCandidate
import NoCompiler.ISA.RV64.Rel.LoweredU

/-! # The finish over requant's contract

`finU`: channel `oc`'s finish of an accumulator `a` (bias, requant as its contract `uq`, zero
point, clamp, low byte), the template `finTU` at the channel's operands. Both sides' symbolic out
values are `finTU` at their operands (`ConvFinal.fin`). -/

namespace Person.Fast
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder

/-- Pure but for the uninterpreted functions: no memory, no heap values. -/
def pureU : Tm → Bool
  | .var _ | .lit _ | .blit _ => true
  | .rop _ a b | .rwop _ a b | .br _ a b => pureU a && pureU b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => pureU a
  | .ite c a b | .uf _ c a b => pureU c && pureU a && pureU b
  | _ => false

theorem eval_congr_pureU {ρ ρ' : Env} (hu : ρ.u = ρ'.u) : ∀ (t : Tm), pureU t = true →
    (∀ i, t.occ i = true → ρ.w i = ρ'.w i) → t.eval ρ = t.eval ρ' := by
  intro t
  induction t with
  | var j => intro _ h; simp [Tm.eval, h j (by simp [Tm.occ])]
  | lit => intro _ _; rfl
  | blit => intro _ _; rfl
  | rop op a b iha ihb | rwop op a b iha ihb | br op a b iha ihb =>
    intro hp h; simp only [pureU, Bool.and_eq_true] at hp
    simp only [Tm.eval, iha hp.1 (fun i hi => h i (by simp [Tm.occ, hi])),
      ihb hp.2 (fun i hi => h i (by simp [Tm.occ, hi]))]
  | uop op a iha | sh op a n iha | shw op a n iha | b2w a iha | bnot a iha =>
    intro hp h; simp only [pureU] at hp
    simp only [Tm.eval, iha hp (fun i hi => h i (by simp [Tm.occ, hi]))]
  | ite c a b ihc iha ihb =>
    intro hp h; simp only [pureU, Bool.and_eq_true] at hp
    simp only [Tm.eval, ihc hp.1.1 (fun i hi => h i (by simp [Tm.occ, hi])),
      iha hp.1.2 (fun i hi => h i (by simp [Tm.occ, hi])),
      ihb hp.2 (fun i hi => h i (by simp [Tm.occ, hi]))]
  | uf k c a b ihc iha ihb =>
    intro hp h; simp only [pureU, Bool.and_eq_true] at hp
    simp only [Tm.eval, hu, ihc hp.1.1 (fun i hi => h i (by simp [Tm.occ, hi])),
      iha hp.1.2 (fun i hi => h i (by simp [Tm.occ, hi])),
      ihb hp.2 (fun i hi => h i (by simp [Tm.occ, hi]))]
  | _ => intro hp _; simp [pureU] at hp

/-- The finish, over the accumulator (200), the multiplier, shift and bias words (201–203). -/
def finTU : Tm :=
  .ite (.br .beq (.var 17) (.lit 0#64))
    (.rop .and (.rop .min (.var 10) (.rop .max (.rwop .addw (.uf 0 (.var 200) (.var 201) (.var 202))
      (.var 13)) (.var 15))) (.lit 0xff#64))
    (.rop .and (.rop .min (.var 10) (.rop .max (.rwop .addw
      (.uf 0 (.rwop .addw (.var 203) (.var 200)) (.var 201) (.var 202)) (.var 13)) (.var 15)))
      (.lit 0xff#64))

theorem finTU_pure : pureU finTU = true := by decide
theorem finTU_vars : finTU.vars.all (fun i => [10, 13, 15, 17, 200, 201, 202, 203].contains i) = true := by
  decide

/-- requant's contract, as the machine reads `uf`. -/
abbrev uq := Person.RqContract.u

/-- The operands (as `ConvNest.finEnv`) and requant's contract. -/
def finEnvU (w0 : Nat → Word) (m : Word → Byte) (oc : Nat) (a : BitVec 32) : Env :=
  { Person.ConvNest.finEnv w0 m oc a with u := uq }

/-- **The finish** of channel `oc` on accumulator `a`. -/
def finU (w0 : Nat → Word) (m : Word → Byte) (oc : Nat) (a : BitVec 32) : BitVec 8 :=
  (finTU.W (finEnvU w0 m oc a)).setWidth 8

/-- `finTU` at any valuation with requant's contract that agrees with `finEnvU` on its variables. -/
theorem finTU_W {ρ : Env} {w0 : Nat → Word} {m : Word → Byte} {oc : Nat} {a : BitVec 32}
    (hu : ρ.u = uq)
    (h : ∀ i ∈ [10, 13, 15, 17, 200, 201, 202, 203], ρ.w i = (finEnvU w0 m oc a).w i) :
    finTU.W ρ = finTU.W (finEnvU w0 m oc a) := by
  unfold Tm.W
  rw [eval_congr_pureU hu finTU finTU_pure (fun i hi => h i ?_)]
  have := List.all_eq_true.1 finTU_vars i (Tm.occ_vars hi)
  simpa using this

end Person.Fast
