import Person.Conv.FastPath.Left.CellValue
import Person.Conv.Arithmetic.FinishContract

/-! L's out byte at a visit over requant's contract: `ConvNest.valL_core` with the finish `finU`
(`finTU` at the operands; the machine's `uf` is `uq`). -/
namespace Person.Fast
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvCmp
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
