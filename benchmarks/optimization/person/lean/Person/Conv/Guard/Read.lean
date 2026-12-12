import Person.Conv.Guard.Spec
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The guard's facts read no changed byte

`guard_reads`: two entry states with the same registers and the same memory at and above
`0x10f000` (every byte the ConvHot image changes lies below: the entry jump, requant and the new
segment) have the same `Hyp` and the same `Guard`, when the entry `sp` lies at or above
`0x10f000` with 32 bytes above it (the stack above the program's code). `Hyp` puts the structures
the guard reads above `sp`, 24 bytes each without wrapping; the stack arguments are at `sp`,
`sp + 8`, `sp + 16`. Every read the terms make is rewritten to the other state's memory, the
side conditions by `bv_omega` from `Hyp`'s facts.
-/

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

def hypTm : List Tm := [.bnot (.br .bltu (.var 2) (.rop .sub (.var 2) (.lit 0x70#64))), .bnot (.br .bltu (.var 10) (.var 2)), .bnot (.br .bltu (.rop .add (.var 10) (.lit 0x18#64)) (.var 10)), .bnot (.br .bltu (.var 13) (.var 2)), .bnot (.br .bltu (.rop .add (.var 13) (.lit 0x18#64)) (.var 13)), .bnot (.br .bltu (.var 15) (.var 2)), .bnot (.br .bltu (.rop .add (.var 15) (.lit 0x18#64)) (.var 15)), .bnot (.br .bltu (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x8#64))) (.var 2)), .bnot (.br .bltu (.rop .add (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x8#64))) (.lit 0x18#64)) (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x8#64))))]

theorem hyp_eq : hypT = hypTm := by native_decide

/-- Memory equal at and above `K`. -/
def AboveEq (K : Nat) (m1 m2 : Word → Byte) : Prop := ∀ y : Word, K ≤ y.toNat → m1 y = m2 y

theorem readLE_above {K : Nat} {m1 m2 : Word → Byte} (hm : AboveEq K m1 m2) {a : Word} {n : Nat}
    (h1 : K ≤ a.toNat) (h2 : a.toNat + n ≤ 2 ^ 64) : readLE m1 a n = readLE m2 a n :=
  Machine.readLE_congr fun i hi => hm _ (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.mod_eq_of_lt (by omega)]
    omega)

/-- A load's width in bytes. -/
def width : LdOp → Nat
  | .lb | .lbu => 1
  | .lh | .lhu => 2
  | .lw | .lwu => 4
  | .ld => 8

theorem loadVal_above {K : Nat} {m1 m2 : Word → Byte} (hm : AboveEq K m1 m2) (op : LdOp) {a : Word}
    (h1 : K ≤ a.toNat) (h2 : a.toNat + width op ≤ 2 ^ 64) : loadVal op m1 a = loadVal op m2 a := by
  cases op <;> simp only [width] at h2 <;> simp only [loadVal, read8, read16, read32, read64] <;>
    rw [readLE_above hm h1 h2]

/-- The terms the lemma covers: loads only from a memory variable, no `ite`, no stores. -/
def shapeOk : Tm → Bool
  | .ld _ (.mvar _) a => shapeOk a
  | .ld .. => false
  | .var _ | .hv .. | .lit _ | .blit _ => true
  | .rop _ a b | .rwop _ a b | .br _ a b => shapeOk a && shapeOk b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => shapeOk a
  | .uf _ a b c => shapeOk a && shapeOk b && shapeOk c
  | .ite .. | .mvar _ | .st .. => false

/-- The loads of a term: width and address. -/
def lds : Tm → List (LdOp × Tm)
  | .ld op _ a => (op, a) :: lds a
  | .rop _ a b | .rwop _ a b | .br _ a b => lds a ++ lds b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => lds a
  | .uf _ a b c => lds a ++ lds b ++ lds c
  | _ => []

/-- A load inside `[K, 2^64)`. -/
def Bnd (K : Nat) (ρ : Env) (p : LdOp × Tm) : Prop :=
  K ≤ (p.2.W ρ).toNat ∧ (p.2.W ρ).toNat + width p.1 ≤ 2 ^ 64

theorem eval_above {K : Nat} {ρ1 ρ2 : Env} (hw : ρ1.w = ρ2.w) (hh : ρ1.h = ρ2.h)
    (hu : ρ1.u = ρ2.u) (hm : ∀ j, AboveEq K (ρ1.m j) (ρ2.m j)) :
    ∀ t : Tm, shapeOk t = true → (∀ p ∈ lds t, Bnd K ρ1 p) → t.eval ρ1 = t.eval ρ2
  | .ld op (.mvar j) a, hs, hb => by
    have ha := eval_above hw hh hu hm a hs fun p hp => hb p (List.mem_cons_of_mem _ hp)
    obtain ⟨b1, b2⟩ := hb (op, a) List.mem_cons_self
    simp only [Tm.W] at b1 b2
    simp only [Tm.eval, V.M_m, ← ha]
    rw [loadVal_above (hm j) op b1 b2]
  | .ld _ (.var _) _, hs, _ | .ld _ (.hv ..) _, hs, _ | .ld _ (.lit _) _, hs, _
  | .ld _ (.rop ..) _, hs, _ | .ld _ (.rwop ..) _, hs, _ | .ld _ (.uop ..) _, hs, _
  | .ld _ (.sh ..) _, hs, _ | .ld _ (.shw ..) _, hs, _ | .ld _ (.ld ..) _, hs, _
  | .ld _ (.uf ..) _, hs, _ | .ld _ (.b2w _) _, hs, _ | .ld _ (.blit _) _, hs, _
  | .ld _ (.br ..) _, hs, _ | .ld _ (.bnot _) _, hs, _ | .ld _ (.ite ..) _, hs, _
  | .ld _ (.st ..) _, hs, _ => by simp [shapeOk] at hs
  | .var _, _, _ => by simp [Tm.eval, hw]
  | .hv .., _, _ => by simp [Tm.eval, hh]
  | .lit _, _, _ | .blit _, _, _ => rfl
  | .rop _ a b, hs, hb | .rwop _ a b, hs, hb | .br _ a b, hs, hb => by
    simp only [shapeOk, Bool.and_eq_true] at hs
    simp only [lds, List.mem_append] at hb
    simp only [Tm.eval, eval_above hw hh hu hm a hs.1 fun p h => hb p (.inl h),
      eval_above hw hh hu hm b hs.2 fun p h => hb p (.inr h)]
  | .uop _ a, hs, hb | .sh _ a _, hs, hb | .shw _ a _, hs, hb | .b2w a, hs, hb
  | .bnot a, hs, hb => by
    simp only [shapeOk] at hs
    simp only [Tm.eval, eval_above hw hh hu hm a hs hb]
  | .uf _ a b c, hs, hb => by
    simp only [shapeOk, Bool.and_eq_true] at hs
    simp only [lds, List.mem_append] at hb
    simp only [Tm.eval, hu, eval_above hw hh hu hm a hs.1.1 fun p h => hb p (.inl (.inl h)),
      eval_above hw hh hu hm b hs.1.2 fun p h => hb p (.inl (.inr h)),
      eval_above hw hh hu hm c hs.2 fun p h => hb p (.inr h)]
  | .ite .., hs, _ | .mvar _, hs, _ | .st .., hs, _ => by simp [shapeOk] at hs

theorem regN_eq {a b : State} (hr : ∀ x, a.reg x = b.reg x) : regN a = regN b := by
  funext r; unfold regN; split <;> simp [hr]

end Person.ConvGuard

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

/-- `ld(sp + 8)`: the eighth argument (a structure's address) on the stack. -/
def p8 : Tm := .ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 8#64))

/-- The structures' bases and the stack pointer. -/
def bases : List Tm := [.var 2, .var 10, .var 13, .var 15, p8]

/-- A load at a base plus at most 24 bytes. -/
def addrOk : LdOp × Tm → Bool
  | (op, .rop .add b (.lit c)) => bases.contains b && decide (c.toNat + width op ≤ 24)
  | (op, b) => bases.contains b && decide (width op ≤ 24)

/-- Every term the guard's facts are made of. -/
theorem terms_ok :
    (hypTm ++ [alignedT, okZeroT]).all (fun t => shapeOk t && (lds t).all addrOk) = true := by
  native_decide

/-- A base inside `[K, 2^64 - 24]`. -/
def BB (K : Nat) (x : Word) : Prop := K ≤ x.toNat ∧ x.toNat + 24 ≤ 2 ^ 64

theorem bnd_of {K : Nat} {ρ : Env} (hb : ∀ b ∈ bases, BB K (b.W ρ)) (p : LdOp × Tm)
    (h : addrOk p = true) : Bnd K ρ p := by
  obtain ⟨op, a⟩ := p
  unfold addrOk at h
  split at h
  · rename_i b c heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := hb b h.1
    have hc := h.2
    have : 1 ≤ width op := by cases op <;> decide
    have hw : (Tm.W ρ (.rop .add b (.lit c))).toNat = (b.W ρ).toNat + c.toNat := by
      show (b.W ρ + c).toNat = _
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Bnd, hw]
    omega
  · rename_i heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := hb _ h.1
    exact ⟨h1, by have := h.2; simp only; omega⟩

/-- The stack pointer at or above `0x10f000` (above every byte the image changes), 24 bytes below
    the top: the stack arguments' room. -/
def SpHigh (s : State) : Prop :=
  0x10f000 ≤ (s.reg Reg.sp).toNat ∧ (s.reg Reg.sp).toNat + 24 ≤ 2 ^ 64

theorem bases_ok {s : State} (hh : Hyp s) (hsp : SpHigh s) :
    ∀ b ∈ bases, BB 0x10f000 (b.W (entryEnv s)) := by
  unfold Hyp at hh
  rw [hyp_eq] at hh
  simp only [hypTm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hh
  simp only [Tm.B, Tm.eval, V.B_b, V.W_w, evalBr, evalR, Bool.not_eq_true',
    decide_eq_false_iff_not, BitVec.not_lt, entryEnv] at hh
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hh
  have e : regN s 2 = s.reg Reg.sp := rfl
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, V.M_m, e] at h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨hs1, hs2⟩ := hsp
  intro b hb
  simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    simp only [BB, p8, Tm.W, Tm.eval, V.W_w, V.M_m, evalR, entryEnv, e] <;> constructor <;> bv_omega

/-- **The guard reads no changed byte**: same registers, same memory from `0x10f000` up. -/
theorem guard_reads {a b : State} (hr : ∀ x, a.reg x = b.reg x)
    (hm : AboveEq 0x10f000 a.mem b.mem) (hsp : SpHigh a) (hh : Hyp a) :
    Hyp b ∧ (Guard a ↔ Guard b) := by
  have he : ∀ t ∈ hypTm ++ [alignedT, okZeroT], t.eval (entryEnv a) = t.eval (entryEnv b) := by
    intro t ht
    have := List.all_eq_true.mp terms_ok t ht
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    exact eval_above (ρ1 := entryEnv a) (ρ2 := entryEnv b) (by simp [entryEnv, regN_eq hr]) rfl rfl
      (fun _ => hm) t this.1
      fun p hp => bnd_of (bases_ok hh hsp) p (this.2 p hp)
  have hB : ∀ t ∈ hypTm ++ [alignedT, okZeroT], t.B (entryEnv a) = t.B (entryEnv b) := fun t ht => by
    simp only [Tm.B, he t ht]
  refine ⟨fun f hf => ?_, ?_⟩
  · rw [hyp_eq] at hf
    rw [← hB f (List.mem_append_left _ hf)]
    exact hh f (hyp_eq ▸ hf)
  · unfold Guard
    rw [hB alignedT (by simp), hB okZeroT (by simp)]

end Person.ConvGuard
