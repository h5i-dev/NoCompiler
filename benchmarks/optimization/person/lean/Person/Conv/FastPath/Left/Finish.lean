import Person.Conv.Arithmetic.Finish
import NoCompiler.Rel.Symbolic.Pure

/-! `fin`: the template `finT` at the channel's operands, read from memory `m`. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder

/-- Memory `m` alone. -/
def mEnv (m : Word → Byte) : Env := ⟨fun _ => 0, fun _ _ => 0, fun _ => m, fun _ _ _ _ => 0⟩

/-- Channel `oc`'s word of the array at `base`, as L loads it. -/
def opT (oc : Nat) (base : Word) : Tm :=
  .ld .lw (.mvar 0) (.rop .sh2add (.lit (BitVec.ofNat 64 oc)) (.lit base))

/-- The operands: the accumulator `a` (sign-extended), channel `oc`'s multiplier, shift and bias
    words, the entry registers `w0`. -/
def finEnv (w0 : Nat → Word) (m : Word → Byte) (oc : Nat) (a : BitVec 32) : Env :=
  { w := fun i =>
      if i = 200 then a.signExtend 64 else
      if i = 201 then (opT oc (w0 11)).W (mEnv m) else
      if i = 202 then (opT oc (w0 12)).W (mEnv m) else
      if i = 203 then (opT oc (w0 17)).W (mEnv m) else w0 i
    h := fun _ _ => 0, m := fun _ => m, u := fun _ _ _ _ => 0 }

/-- **The finish** of channel `oc` on accumulator `a`. -/
def finL (w0 : Nat → Word) (m : Word → Byte) (oc : Nat) (a : BitVec 32) : BitVec 8 :=
  (finT.W (finEnv w0 m oc a)).setWidth 8

theorem finT_pure : finT.pure' = true := by native_decide
theorem finT_vars : finT.vars.all (fun i => [10, 13, 15, 17, 200, 201, 202, 203].contains i) = true := by
  native_decide

/-- `finT` at any valuation that agrees with `finEnv` on its variables. -/
theorem finT_W {ρ : Env} {w0 : Nat → Word} {m : Word → Byte} {oc : Nat} {a : BitVec 32}
    (h : ∀ i ∈ [10, 13, 15, 17, 200, 201, 202, 203], ρ.w i = (finEnv w0 m oc a).w i) :
    finT.W ρ = finT.W (finEnv w0 m oc a) := by
  unfold Tm.W
  rw [Tm.eval_congr_pure finT finT_pure (fun i hi => h i ?_)]
  have := List.all_eq_true.1 finT_vars i (Tm.occ_vars hi)
  simpa using this

end Person.ConvNest
