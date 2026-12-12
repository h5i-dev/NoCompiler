import Person.Conv.FastPath.Left.Finish
import NoCompiler.Rel.Checker.Gen.Sound
import NoCompiler.Rel.Symbolic.Agree

/-! `vL` (L's out byte at a visit) is `finT` at its operands. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem σL_isW : ∀ i t, σL i = some t → isWT t = true := by
  intro i t h
  unfold σL at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h

/-- L's atom for channel `oc`'s word of the array in register `b`. -/
def atomL (b : Nat) : Tm := .ld .lw (.mvar 1) (.rop .sh2add (.var 35) (.var b))

theorem vL_W {ρ : Env} {w0 : Nat → Word} {m : Word → Byte} {oc : Nat} {a : BitVec 32}
    (hw : ∀ i, i < 32 → ρ.w i = w0 i) (hs : ρ.w (fb 0) = a.signExtend 64)
    (h1 : (atomL 11).W ρ = (opT oc (w0 11)).W (mEnv m))
    (h2 : (atomL 12).W ρ = (opT oc (w0 12)).W (mEnv m))
    (h3 : (atomL 17).W ρ = (opT oc (w0 17)).W (mEnv m)) :
    vL.W ρ = finT.W (finEnv w0 m oc a) := by
  have e : vL.W ρ = finT.W (ρ.cutUsing σL fun _ => none) := by
    unfold vL Tm.W
    rw [substUsing_eval' ρ σL_isW (fun _ _ h => by cases h)]
  rw [e]
  apply finT_W
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Env.cutUsing, σL, finEnv] <;> simp (config := { decide := true })
  · exact hw 10 (by omega)
  · exact hw 13 (by omega)
  · exact hw 15 (by omega)
  · exact hw 17 (by omega)
  · exact hs
  · exact h1
  · exact h2
  · exact h3

/-- An operand: L's load at the head reads what `m` holds there. -/
theorem atomL_W {ρ : Env} {w0 : Nat → Word} {m : Word → Byte} {oc : Nat} (b : Nat)
    (hoc : ρ.w 35 = BitVec.ofNat 64 oc) (hb : ρ.w b = w0 b)
    (hm : ∀ i, i < 4 → ρ.m 1 (evalR .sh2add (BitVec.ofNat 64 oc) (w0 b) + BitVec.ofNat 64 i) =
      m (evalR .sh2add (BitVec.ofNat 64 oc) (w0 b) + BitVec.ofNat 64 i)) :
    (atomL b).W ρ = (opT oc (w0 b)).W (mEnv m) := by
  simp only [atomL, opT, Tm.W, Tm.eval, mEnv, V.W_w, V.M_m]
  rw [hoc, hb]
  simp only [loadVal]
  rw [readLE_congr 4 _ hm]

end Person.ConvNest
