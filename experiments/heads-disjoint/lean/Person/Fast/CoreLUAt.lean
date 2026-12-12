import Person.Conv.FastPath.Left.CellValue

/-! `valLU_core` without a placement order: the memory premises name only the bytes the visit
reads — the input pixel's and the filter row's `D` bytes, and channel `oc`'s words of the three
requant arrays — as modular spans from their bases, instead of "below the output, below `sp`". -/
namespace Person.Fast
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder Person.Conv.FastPath.Compare
open Person.ConvNest

/-- `x` is among the `len` bytes from `base` (modular). -/
def InSpan (base : Word) (len : Nat) (x : Word) : Prop := (x - base).toNat < len

theorem inSpan_add (B : Word) {k len : Nat} (hk : k < len) (small : k < 2 ^ 64) :
    InSpan B len (B + BitVec.ofNat 64 k) := by
  unfold InSpan
  rw [show B + BitVec.ofNat 64 k - B = BitVec.ofNat 64 k by simp, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small]
  exact hk

section
variable {ρ : Env} {w0 : Nat → Word} {m : Word → Byte}

theorem valLU_core_at {J : SumSpec} {oA : Rel.Side} (hu : ρ.u = uq)
    (hw : ∀ i, i < 32 → ρ.w i = w0 i)
    (hJ : ρ.w (fb 0) = J.rhs oA ρ)
    (hg : J.g = gL) (hN : J.N = .var 36) (hk : J.k = 32) (ha : J.a = 33) (hw32 : J.w32 = true)
    (hpin : ∀ q ∈ tgL, (J.bEnv oA ρ).w q.1 = q.2.W ρ)
    (hmJ : ∀ x : Word, InSpan (ρ.w 14) (ρ.w 3 * ρ.w 4 * ρ.w 31).toNat x ∨
      InSpan (ρ.w 16) (ρ.w 30 * ρ.w 31).toNat x → (J.bEnv oA ρ).m 1 x = m x)
    (hm : ∀ b, b = 11 ∨ b = 12 ∨ b = 17 → ∀ x : Word,
      InSpan (ρ.w b) (4 * (ρ.w 30).toNat) x → ρ.m 1 x = m x)
    (hy : ρ.w 33 < ρ.w 3) (hx : ρ.w 34 < ρ.w 4) (hoc : ρ.w 35 < ρ.w 30)
    (hH : ρ.w 3 ≤ 128#64) (hW : ρ.w 4 ≤ 128#64) (hOD : ρ.w 30 ≤ 256#64) (hD : ρ.w 31 ≤ 256#64)
    (hD1 : 1 ≤ (ρ.w 31).toNat) :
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
  have hOD' := BitVec.le_def.1 hOD; simp only [BitVec.toNat_ofNat] at hOD'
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
      exact hmJ _ (.inl (inSpan_add _ hk (Nat.lt_trans hk (BitVec.isLt _)))))
    (fun i hi => by
      have hk : (ρ.w 35).toNat * (ρ.w 31).toNat + i < (ρ.w 30 * ρ.w 31).toNat := by
        rw [e2]
        have : ((ρ.w 35).toNat + 1) * (ρ.w 31).toNat ≤ (ρ.w 30).toNat * (ρ.w 31).toNat :=
          Nat.mul_le_mul_right _ hoc'
        rw [Nat.succ_mul] at this; omega
      exact hmJ _ (.inr (inSpan_add _ hk (Nat.lt_trans hk (BitVec.isLt _)))))
  rw [← hJ] at hacc
  have atom (b : Nat) (hb32 : b < 32) (hb : b = 11 ∨ b = 12 ∨ b = 17) :
      (atomL b).W ρ = (opT (ρ.w 35).toNat (w0 b)).W (mEnv m) := by
    apply atomL_W b (by simp) (hw b hb32)
    intro i hi
    rw [sh2_word, ← hw b hb32]
    exact hm b hb _ (inSpan_add _ (by omega) (by omega))
  have hv := vLU_W (w0 := w0) hu (m := m) (oc := (ρ.w 35).toNat) hw hacc
    (atom 11 (by decide) (.inl rfl)) (atom 12 (by decide) (.inr (.inl rfl)))
    (atom 17 (by decide) (.inr (.inr rfl)))
  rw [hv]; rfl

end

end Person.Fast
