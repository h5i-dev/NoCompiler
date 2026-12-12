import Person.Conv.Arithmetic.Finish
import Person.Conv.FastPath.Left.Accumulator
import Person.Conv.Arithmetic.Below
import Person.Conv.Arithmetic.LeftVisit
import NoCompiler.Rel.Checker.Gen.Sound
import NoCompiler.Rel.Symbolic.Agree

/-! L's out byte at a visit over requant's contract (`vLU`, the finish `finTU` at L's operands
`σL`), from the sum jump's result and the head's facts (as words): `valLU_core`, the finish `finU`
of channel `oc` on `accL` over the head memory `m` (which agrees with `ρ`'s memory below the
output). -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder Person.Conv.FastPath.Compare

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

theorem rm_word (a b c d : Word) :
    (a * b + c) * d = BitVec.ofNat 64 ((a.toNat * b.toNat + c.toNat) * d.toNat) := by
  simp [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat]

theorem sh2_word (oc : Nat) (B : Word) (i : Nat) :
    evalR .sh2add (BitVec.ofNat 64 oc) B + BitVec.ofNat 64 i = B + BitVec.ofNat 64 (4 * oc + i) := by
  simp only [evalR, BitVec.ofNat_add, BitVec.ofNat_mul]
  have : BitVec.ofNat 64 oc <<< 2 = BitVec.ofNat 64 4 * BitVec.ofNat 64 oc := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]; rw [BitVec.mul_comm]; rfl
  rw [this]; ac_rfl

theorem prod3_small {H W D : Word} (hH : H ≤ 128#64) (hW : W ≤ 128#64) (hD : D ≤ 256#64) :
    (H * W * D).toNat = H.toNat * W.toNat * D.toNat := by
  have hH' := BitVec.le_def.1 hH; have hW' := BitVec.le_def.1 hW; have hD' := BitVec.le_def.1 hD
  simp only [BitVec.toNat_ofNat] at hH' hW' hD'
  have hb := NestArith.hwod (H := H.toNat) (W := W.toNat) (OD := D.toNat) (by omega) (by omega) (by omega)
  have h2 : H.toNat * W.toNat ≤ 2 ^ 14 := by have := Nat.mul_le_mul hH' hW'; omega
  rw [BitVec.toNat_mul, BitVec.toNat_mul, Nat.mod_eq_of_lt (a := H.toNat * W.toNat) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem prod2_small {A D : Word} (hA : A ≤ 256#64) (hD : D ≤ 256#64) : (A * D).toNat = A.toNat * D.toNat := by
  have hA' := BitVec.le_def.1 hA; have hD' := BitVec.le_def.1 hD
  simp only [BitVec.toNat_ofNat] at hA' hD'
  have := Nat.mul_le_mul hA' hD'
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]

theorem four_small {A : Word} (hA : A ≤ 256#64) : (4 * A).toNat = 4 * A.toNat := by
  have hA' := BitVec.le_def.1 hA
  simp only [BitVec.toNat_ofNat] at hA'
  rw [BitVec.toNat_mul]; simp; omega

section
variable {ρ : Env} {w0 : Nat → Word} {m : Word → Byte}

/-- Channel `oc`'s word of the array at `w0 b` (`[w0 b, w0 b + 4·OD)` below `O`), as `m` holds it. -/
theorem atom_m (hw : ∀ i, i < 32 → ρ.w i = w0 i) {b : Nat} (hb32 : b < 32)
    (hm : ∀ x : Word, x.toNat < (ρ.w 29).toNat → ρ.m 1 x = m x)
    (hoc : ρ.w 35 < ρ.w 30) (hOD : ρ.w 30 ≤ 256#64)
    (h1 : ρ.w b ≤ ρ.w b + 4 * ρ.w 30) (h2 : ρ.w b + 4 * ρ.w 30 ≤ ρ.w 29) :
    (atomL b).W ρ = (opT (ρ.w 35).toNat (w0 b)).W (mEnv m) := by
  apply atomL_W b (by simp) (hw b hb32)
  intro i hi
  rw [sh2_word, ← hw b hb32]
  have hoc' := BitVec.lt_def.1 hoc
  have h4 := four_small hOD
  obtain ⟨-, hlt⟩ := NestArith.below h1 h2 (k := 4 * (ρ.w 35).toNat + i) (by rw [h4]; omega)
  exact hm _ (by rw [(NestArith.below h1 h2 (k := 4 * (ρ.w 35).toNat + i) (by rw [h4]; omega)).1]; omega)


end


end Person.ConvNest

namespace Person.Fast
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder Person.Conv.FastPath.Compare
open Person.ConvNest

/-- L's out byte at a visit. -/
def vLU : Tm := substUsing σL (fun _ => none) finTU

theorem vLU_W {ρ : Env} {w0 : Nat → Word} {m : Word → Byte} {oc : Nat} {a : BitVec 32}
    (hu : ρ.u = uq) (hw : ∀ i, i < 32 → ρ.w i = w0 i) (hs : ρ.w (fb 0) = a.signExtend 64)
    (h1 : (atomL 11).W ρ = (opT oc (w0 11)).W (mEnv m))
    (h2 : (atomL 12).W ρ = (opT oc (w0 12)).W (mEnv m))
    (h3 : (atomL 17).W ρ = (opT oc (w0 17)).W (mEnv m)) :
    vLU.W ρ = finTU.W (finEnvU w0 m oc a) := by
  have e : vLU.W ρ = finTU.W (ρ.cutUsing σL fun _ => none) := by
    unfold vLU Tm.W
    rw [substUsing_eval' ρ σL_isW (fun _ _ h => by cases h)]
  rw [e]
  apply finTU_W (by simpa [Env.cutUsing] using hu)
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Env.cutUsing, σL, finEnvU, finEnv] <;> simp (config := { decide := true })
  · exact hw 10 (by omega)
  · exact hw 13 (by omega)
  · exact hw 15 (by omega)
  · exact hw 17 (by omega)
  · exact hs
  · exact h1
  · exact h2
  · exact h3

section
variable {ρ : Env} {w0 : Nat → Word} {m : Word → Byte}

theorem valLU_core {J : SumSpec} {oA : Rel.Side} (hu : ρ.u = uq) (hw : ∀ i, i < 32 → ρ.w i = w0 i)
    (hJ : ρ.w (fb 0) = J.rhs oA ρ)
    (hg : J.g = gL) (hN : J.N = .var 36) (hk : J.k = 32) (ha : J.a = 33) (hw32 : J.w32 = true)
    (hpin : ∀ q ∈ tgL, (J.bEnv oA ρ).w q.1 = q.2.W ρ)
    (hmJ : ∀ x : Word, x.toNat < (ρ.w 2).toNat → (J.bEnv oA ρ).m 1 x = ρ.m 1 x)
    (hm : ∀ x : Word, x.toNat < (ρ.w 29).toNat → ρ.m 1 x = m x)
    (hy : ρ.w 33 < ρ.w 3) (hx : ρ.w 34 < ρ.w 4) (hoc : ρ.w 35 < ρ.w 30)
    (hH : ρ.w 3 ≤ 128#64) (hW : ρ.w 4 ≤ 128#64) (hOD : ρ.w 30 ≤ 256#64) (hD : ρ.w 31 ≤ 256#64)
    (hD1 : 1 ≤ (ρ.w 31).toNat) (hOsp : (ρ.w 29).toNat ≤ (ρ.w 2).toNat)
    (hIN1 : ρ.w 14 ≤ ρ.w 14 + ρ.w 3 * ρ.w 4 * ρ.w 31) (hIN2 : ρ.w 14 + ρ.w 3 * ρ.w 4 * ρ.w 31 ≤ ρ.w 29)
    (hFL1 : ρ.w 16 ≤ ρ.w 16 + ρ.w 30 * ρ.w 31) (hFL2 : ρ.w 16 + ρ.w 30 * ρ.w 31 ≤ ρ.w 29)
    (hMU1 : ρ.w 11 ≤ ρ.w 11 + 4 * ρ.w 30) (hMU2 : ρ.w 11 + 4 * ρ.w 30 ≤ ρ.w 29)
    (hSH1 : ρ.w 12 ≤ ρ.w 12 + 4 * ρ.w 30) (hSH2 : ρ.w 12 + 4 * ρ.w 30 ≤ ρ.w 29)
    (hBI1 : ρ.w 17 ≤ ρ.w 17 + 4 * ρ.w 30) (hBI2 : ρ.w 17 + 4 * ρ.w 30 ≤ ρ.w 29) :
    (vLU.W ρ).setWidth 8 = finU w0 m (ρ.w 35).toNat
      (accL (ρ.w 31).toNat (fW m (ρ.w 16) (ρ.w 31).toNat (ρ.w 35).toNat)
        (xIn m (ρ.w 14) (ρ.w 31).toNat ((ρ.w 33).toNat * (ρ.w 4).toNat + (ρ.w 34).toNat))) := by
  have pin := fun i t (h : (i, t) ∈ tgL) => hpin (i, t) h
  have h32 := pin 32 (.lit 0) (by simp [tgL]); have h33 := pin 33 (.lit 0) (by simp [tgL])
  have h37 := pin 37 (.lit 128) (by simp [tgL]); have h36 := pin 36 (.var 31) (by simp [tgL])
  have h34 := pin 34 (.rop .add (.var 14) (.rop .mul (.rop .add (.rop .mul (.var 33) (.var 4)) (.var 34)) (.var 31)))
    (by simp [tgL])
  have h35 := pin 35 (.rop .add (.var 16) (.rop .mul (.var 35) (.var 31))) (by simp [tgL])
  simp only [Tm.W_lit, Tm.W_var, Tm.W_rop, evalR] at h32 h33 h37 h36 h34 h35
  have hy' := BitVec.lt_def.1 hy; have hx' := BitVec.lt_def.1 hx; have hoc' := BitVec.lt_def.1 hoc
  have hD' := BitVec.le_def.1 hD; simp only [BitVec.toNat_ofNat] at hD'
  have e3 := prod3_small hH hW hD
  have e2 := prod2_small hOD hD
  have hacc := rhs_accL (IN := ρ.w 14) (FLb := ρ.w 16) (D := (ρ.w 31).toNat)
    (p := (ρ.w 33).toNat * (ρ.w 4).toNat + (ρ.w 34).toNat) (oc := (ρ.w 35).toNat) J oA ρ m hg hN hk ha hw32
    h32 h33 h37 (by rw [h36]; simp) hD1
    (by rw [h34, rm_word]) (by rw [h35]; simp [BitVec.ofNat_mul, BitVec.ofNat_toNat])
    (by omega)
    (fun i hi => by
      have hk : ((ρ.w 33).toNat * (ρ.w 4).toNat + (ρ.w 34).toNat) * (ρ.w 31).toNat + i <
          (ρ.w 3 * ρ.w 4 * ρ.w 31).toNat := by
        rw [e3]; exact NestArith.rm_nat hy' hx' hi
      obtain ⟨he, hlt⟩ := NestArith.below hIN1 hIN2 hk
      rw [hmJ _ (by omega), hm _ (by omega)])
    (fun i hi => by
      have hk : (ρ.w 35).toNat * (ρ.w 31).toNat + i < (ρ.w 30 * ρ.w 31).toNat := by
        rw [e2]
        have : ((ρ.w 35).toNat + 1) * (ρ.w 31).toNat ≤ (ρ.w 30).toNat * (ρ.w 31).toNat :=
          Nat.mul_le_mul_right _ hoc'
        rw [Nat.succ_mul] at this; omega
      obtain ⟨he, hlt⟩ := NestArith.below hFL1 hFL2 hk
      rw [hmJ _ (by omega), hm _ (by omega)])
  rw [← hJ] at hacc
  have hv := vLU_W (w0 := w0) hu (m := m) (oc := (ρ.w 35).toNat) hw hacc
    (atom_m hw (by omega) hm hoc hOD hMU1 hMU2) (atom_m hw (by omega) hm hoc hOD hSH1 hSH2)
    (atom_m hw (by omega) hm hoc hOD hBI1 hBI2)
  rw [hv]; rfl

end

end Person.Fast
