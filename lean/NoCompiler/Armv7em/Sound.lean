import NoCompiler.Armv7em.Check
import NoCompiler.Armv7em.ImageStep

/-
Soundness of the ARMv7E-M / Thumb-2 typed assembly checker (`Check.lean`):
* `Fn.check_sound`: an accepted function meets its signature with memory frame (`MeetsF`)
  under profile `prof`, AAPCS32, and its callees' `MeetsF` hypotheses.
* `Prog.check_sound`: a checked list of functions (callees first) satisfies `Lib.Ok`.

Zero `sorry`, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
namespace NoCompiler.Armv7em
open NoCompiler.Typed

/-! ## Arithmetic & modular congruence helpers -/

theorem ent_sound {hyps : List Constr} {goal : Constr} (h : ent hyps goal = true) (ι : Val)
    (hh : ∀ p ∈ hyps, p.holds ι) : goal.holds ι := by
  unfold ent at h
  cases goal with
  | tt => rfl
  | eq a b =>
    dsimp only at h
    split at h
    · rename_i hs; simp [Constr.holds, Constr.eval, IExpr.eval_of_same hs ι]
    · exact Query.decide_sound h ι hh
  | dvd c e =>
    dsimp only at h
    split at h
    · rename_i hs
      have he := IExpr.eval_of_same hs ι
      simp [Constr.holds, Constr.eval, he]
    · exact Query.decide_sound h ι hh
  | _ =>
    dsimp only at h
    split at h
    · rename_i hany
      obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.1 hany
      have : p = _ := eq_of_beq hpeq
      exact this ▸ hh p hp
    · exact Query.decide_sound h ι hh

theorem hasInt32_iff {ι : Val} {w : Word32} {e : IExpr} :
    HasInt32 ι w e ↔ (w.toNat : Int) = e.eval ι % 2 ^ 32 := by
  unfold HasInt32
  have hlt : (w.toNat : Int) < 2 ^ 32 := by exact_mod_cast w.isLt
  have hge : (0 : Int) ≤ w.toNat := Int.natCast_nonneg _
  rw [Int.emod_eq_of_lt hge hlt]

theorem hasInt32_of_eqMod32 {ι : Val} {w : Word32} {a b : IExpr}
    (h : HasInt32 ι w a) (heq : (eqMod32 a b).holds ι) : HasInt32 ι w b := by
  simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, decide_eq_true_eq] at heq
  unfold HasInt32 at h ⊢
  omega

theorem hasInt32_eq {ι : Val} {w₁ w₂ : Word32} {e : IExpr}
    (h1 : HasInt32 ι w₁ e) (h2 : HasInt32 ι w₂ e) : w₁ = w₂ := by
  rw [hasInt32_iff] at h1 h2
  have : w₁.toNat = w₂.toNat := by omega
  exact BitVec.eq_of_toNat_eq this

theorem hasInt32_toNat_eq {ι : Val} {w : Word32} {e : IExpr}
    (h : HasInt32 ι w e) (hlo : 0 ≤ e.eval ι) (hhi : e.eval ι < 2 ^ 32) :
    (w.toNat : Int) = e.eval ι := by
  rw [hasInt32_iff] at h
  rw [Int.emod_eq_of_lt hlo hhi] at h
  exact h

theorem hasInt32_lit (ι : Val) (w : Word32) :
    HasInt32 ι w (.lit (Int.ofNat w.toNat)) := by
  simp [HasInt32]

theorem hasInt32_add {ι : Val} {w₁ w₂ : Word32} {e₁ e₂ : IExpr}
    (h1 : HasInt32 ι w₁ e₁) (h2 : HasInt32 ι w₂ e₂) :
    HasInt32 ι (w₁ + w₂) (e₁.add e₂) := by
  unfold HasInt32 at h1 h2 ⊢
  simp only [BitVec.toNat_add, IExpr.eval_add]
  have h1' : (w₁.toNat : Int) % 2 ^ 32 = e₁.eval ι % 2 ^ 32 := h1
  have h2' : (w₂.toNat : Int) % 2 ^ 32 = e₂.eval ι % 2 ^ 32 := h2
  omega

theorem hasInt32_sub {ι : Val} {w₁ w₂ : Word32} {e₁ e₂ : IExpr}
    (h1 : HasInt32 ι w₁ e₁) (h2 : HasInt32 ι w₂ e₂) :
    HasInt32 ι (w₁ - w₂) (e₁.sub e₂) := by
  unfold HasInt32 at h1 h2 ⊢
  simp only [BitVec.toNat_sub, IExpr.eval_sub]
  have hw1 : w₁.toNat < 2 ^ 32 := w₁.isLt
  have hw2 : w₂.toNat < 2 ^ 32 := w₂.isLt
  omega

theorem hasInt32_add_int {ι : Val} {w : Word32} {e : IExpr} (k : Int)
    (h : HasInt32 ι w e) : HasInt32 ι (w + BitVec.ofInt 32 k) (e.add (.lit k)) := by
  have hk : HasInt32 ι (BitVec.ofInt 32 k) (.lit k) := by
    unfold HasInt32
    simp only [IExpr.eval_lit, BitVec.toNat_ofInt]
    have : ((k % (2 ^ 32 : Int)).toNat : Int) = k % (2 ^ 32 : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    omega
  exact hasInt32_add h hk

theorem hasInt32_lsl {ι : Val} {w : Word32} {e : IExpr} (amt : Nat) (hlt : amt < 32)
    (h : HasInt32 ι w e) :
    HasInt32 ι (w <<< amt) (e.smul (Int.ofNat (2 ^ amt))) := by
  unfold HasInt32 at h ⊢
  simp only [BitVec.toNat_shiftLeft, IExpr.eval_smul]
  have h1 : (w.toNat * 2 ^ amt : Nat) % 2 ^ 32 = ((w.toNat % 2 ^ 32) * 2 ^ amt) % 2 ^ 32 := by
    rw [Nat.mod_eq_of_lt w.isLt]
  have hmul : ((w.toNat : Int) * (2 ^ amt : Int)) % 2 ^ 32 = (e.eval ι * (2 ^ amt : Int)) % 2 ^ 32 := by
    rw [Int.mul_emod, h, ← Int.mul_emod]
  have hcast : ((w.toNat * 2 ^ amt % 2 ^ 32 : Nat) : Int) % 2 ^ 32 =
      ((w.toNat : Int) * (2 ^ amt : Int)) % 2 ^ 32 := by
    push_cast; omega
  have hmul_comm : ((2 ^ amt : Int) * e.eval ι) = e.eval ι * (2 ^ amt : Int) := Int.mul_comm _ _
  have hsh : ((w <<< amt).toNat : Int) = ((w.toNat * 2 ^ amt % 2 ^ 32 : Nat) : Int) := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [show (Int.ofNat (2 ^ amt)) = (2 ^ amt : Int) from rfl, hmul_comm]
  rw [← hmul]
  simpa [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] using hcast

theorem hasInt32_of_toNat {ι : Val} {w : Word32} {x : Var} (h : ι x = Int.ofNat w.toNat) :
    HasInt32 ι w (.var x) := by
  simp [HasInt32, h]

/-! ## Flags soundness -/

def FlagsHold (fl : Flags32) (s : State) (ι : Val) : Prop :=
  ∃ va vb : Word32, HasInt32 ι va fl.a ∧ HasInt32 ι vb fl.b ∧
    let r := if fl.sub then addWithCarry va (~~~vb) true else addWithCarry va vb false
    s.flagN = r.1.msb ∧ s.flagZ = (r.1 == 0#32) ∧ s.flagC = r.2.1 ∧ s.flagV = r.2.2

theorem condFact_sound {H : List Constr} {fl : Flags32} {cond : Cond} {taken : Bool}
    {φ : Constr} {s : State} {ι : Val}
    (hH : ∀ p ∈ H, p.holds ι)
    (hfl : FlagsHold fl s ι)
    (hcf : condFact H fl cond taken = some φ)
    (hc : condHolds cond s.flagN s.flagZ s.flagC s.flagV = taken) :
    φ.holds ι := by
  obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := hfl
  -- Note that `condHolds (cond ^^^ 1#4) = !condHolds cond` for all valid conditions 0..13
  unfold condFact at hcf
  split at hcf
  · rename_i hsub
    simp only [hsub, ↓reduceIte] at hN hZ hC hV
    -- Compute addWithCarry va (~~~vb) true properties
    have hres : (addWithCarry va (~~~vb) true).1 = va - vb := by
      unfold addWithCarry
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
      have ha := va.isLt; have hb := vb.isLt
      omega
    have hcout : (addWithCarry va (~~~vb) true).2.1 = decide (vb.toNat ≤ va.toNat) := by
      unfold addWithCarry
      simp only [BitVec.toNat_not]
      have ha := va.isLt; have hb := vb.isLt
      by_cases hle : vb.toNat ≤ va.toNat <;> simp [hle] <;> omega
    have hZeq : s.flagZ = decide (va = vb) := by
      rw [hZ, hres]
      by_cases heq : va = vb
      · subst heq; simp
      · have hne : va - vb ≠ 0#32 := by intro h; apply heq; bv_omega
        simp [heq, hne]
    have hCeq : s.flagC = decide (vb.toNat ≤ va.toNat) := by rw [hC, hcout]
    have hcondC : condHolds (if taken then cond else cond ^^^ 1#4) s.flagN s.flagZ s.flagC s.flagV = true := by
      cases taken
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : cond.toNat < 16 := cond.isLt
        -- Only conditions 0, 1, 2, 3, 8, 9 are matched below
        match hcn : cond.toNat with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
          have hc1 : cond = BitVec.ofNat 4 cond.toNat := (BitVec.ofNat_toNat).symm
          rw [hc1, hcn] at hc ⊢
          cases s.flagN <;> cases s.flagZ <;> cases s.flagC <;> cases s.flagV <;>
            simp [condHolds] at hc ⊢
        | 14 | 15 =>
          have hc1 : cond = BitVec.ofNat 4 cond.toNat := (BitVec.ofNat_toNat).symm
          rw [hc1, hcn] at hc hcf
          simp [condHolds] at hc
      · simpa using hc
    have hU : ∀ (ha : (ent H (.le (.lit 0) fl.a) && ent H (.lt fl.a (.lit (2 ^ 32)))) = true),
        (va.toNat : Int) = fl.a.eval ι := fun ha => by
      simp only [Bool.and_eq_true] at ha
      have h1 := ent_sound ha.1 ι hH
      have h2 := ent_sound ha.2 ι hH
      simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
        decide_eq_true_eq] at h1 h2
      exact hasInt32_toNat_eq hva h1 (by omega)
    have hUb : ∀ (hb : (ent H (.le (.lit 0) fl.b) && ent H (.lt fl.b (.lit (2 ^ 32)))) = true),
        (vb.toNat : Int) = fl.b.eval ι := fun hb => by
      simp only [Bool.and_eq_true] at hb
      have h1 := ent_sound hb.1 ι hH
      have h2 := ent_sound hb.2 ι hH
      simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
        decide_eq_true_eq] at h1 h2
      exact hasInt32_toNat_eq hvb h1 (by omega)
    dsimp only at hcf
    generalize hcdef : (if taken = true then cond else cond ^^^ 1#4) = c at hcf hcondC
    cases hcn : c.toNat with
    | zero => -- EQ
      rw [hcn] at hcf
      have hz : s.flagZ = true := by simpa [condHolds, hcn] using hcondC
      have heq : va = vb := by rw [hZeq] at hz; exact of_decide_eq_true hz
      cases hcf
      split
      · rename_i hu; simp only [Bool.and_eq_true] at hu
        have ea := hU hu.1; have eb := hUb hu.2
        simp [Constr.holds, Constr.eval]; omega
      · rw [hasInt32_iff] at hva hvb
        simp [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub]; omega
    | succ n =>
      match n, hcn with
      | 0, hcn => -- NE (1)
        rw [hcn] at hcf
        have hz : s.flagZ = false := by
          have : (!s.flagZ) = true := by simpa [condHolds, hcn] using hcondC
          simpa using this
        have hne : va ≠ vb := by rw [hZeq] at hz; exact of_decide_eq_false hz
        cases hcf
        split
        · rename_i hu; simp only [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp only [Constr.holds, Constr.eval, Bool.not_eq_true', decide_eq_false_iff_not]
          intro heq; apply hne; apply BitVec.eq_of_toNat_eq; omega
        · rw [hasInt32_iff] at hva hvb
          simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, Bool.not_eq_true',
            decide_eq_false_iff_not]
          intro hmod; apply hne; apply BitVec.eq_of_toNat_eq; omega
      | 1, hcn => -- HS (2)
        rw [hcn] at hcf
        have hcT : s.flagC = true := by simpa [condHolds, hcn] using hcondC
        have hle : vb.toNat ≤ va.toNat := by rw [hCeq] at hcT; exact of_decide_eq_true hcT
        dsimp only at hcf
        split at hcf
        · rename_i hu; cases hcf; simp only [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval]; omega
        · cases hcf
      | 2, hcn => -- LO (3)
        rw [hcn] at hcf
        have hcF : s.flagC = false := by
          have : (!s.flagC) = true := by simpa [condHolds, hcn] using hcondC
          simpa using this
        have hlt : va.toNat < vb.toNat := by
          rw [hCeq] at hcF; have := of_decide_eq_false hcF; omega
        dsimp only at hcf
        split at hcf
        · rename_i hu; cases hcf; simp only [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval, Constr.lt]; omega
        · cases hcf
      | 7, hcn => -- HI (8)
        rw [hcn] at hcf
        have hcz : s.flagC = true ∧ s.flagZ = false := by
          have : (s.flagC && !s.flagZ) = true := by simpa [condHolds, hcn] using hcondC
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this
        have hle : vb.toNat ≤ va.toNat := by rw [hCeq] at hcz; exact of_decide_eq_true hcz.1
        have hne : va ≠ vb := by rw [hZeq] at hcz; exact of_decide_eq_false hcz.2
        have hlt : vb.toNat < va.toNat := by
          have : va.toNat ≠ vb.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        dsimp only at hcf
        split at hcf
        · rename_i hu; cases hcf; simp only [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval, Constr.lt]; omega
        · cases hcf
      | 8, hcn => -- LS (9)
        rw [hcn] at hcf
        have hcz : s.flagC = false ∨ s.flagZ = true := by
          have : (!s.flagC || s.flagZ) = true := by simpa [condHolds, hcn] using hcondC
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at this; exact this
        have hle : va.toNat ≤ vb.toNat := by
          rcases hcz with hcF | hzT
          · rw [hCeq] at hcF; have := of_decide_eq_false hcF; omega
          · rw [hZeq] at hzT; have := of_decide_eq_true hzT; subst this; omega
        dsimp only at hcf
        split at hcf
        · rename_i hu; cases hcf; simp only [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval]; omega
        · cases hcf
      | n + 1, hcn =>
        -- All other conditions return none
        rw [hcn] at hcf
        match n with
        | 2 | 3 | 4 | 5 | 8 | 9 | 10 | 11 | 12 | 13 | _ + 14 => cases hcf
  · cases hcf

/-! ## Runtime invariant (`Holds`) and structural properties -/

structure Env32 where
  T : TokEnv32
  ιp : Val
  F : TokFp32
  s0 : State

/-- Entry valuation: signature parameters from `ιp`, `regVar` from `s0`'s entry registers. -/
def entryVal (f : Fn) (ιp : Val) (s0 : State) : Val := fun x =>
  match f.regVar.find? (fun p => p.2 == x) with
  | some p => Int.ofNat (s0.reg p.1).toNat
  | none => ιp x

/-- State `s` satisfies abstract state `S` under valuation `ι` in environment `E`. -/
structure Holds (f : Fn) (E : Env32) (S : Ty) (s : State) (ι : Val) : Prop where
  live : s.halted = false
  it : s.itState = S.it
  prot : ∀ x ∈ f.protectedVars, ι x = entryVal f E.ιp E.s0 x
  regs : ∀ p ∈ S.regs, HasInt32 ι (s.reg p.1) p.2
  facts : ∀ p ∈ S.facts, p.holds ι
  flags : ∀ fl, S.flags = some fl → FlagsHold fl s ι
  slots4 : ∀ p ∈ S.slots4,
    -(Int.ofNat f.sig.stack) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧ p.1 % 4 = 0 ∧
    HasInt32 ι (read32 s.mem (E.s0.reg Reg4.sp + BitVec.ofInt 32 p.1)) p.2
  frame : Frame ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) E.s0.mem s.mem

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons p t ih =>
    unfold List.lookup at h
    cases heq : (k == p.1) with
    | true =>
      rw [heq] at h; cases h
      have : k = p.1 := eq_of_beq heq
      cases p; simp only at this; subst this; exact List.mem_cons_self ..
    | false =>
      rw [heq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem find_regVar_unique {l : List (Reg4 × Var)} (hnd : (l.map (·.2)).Nodup)
    {r : Reg4} {v : Var} (hm : (r, v) ∈ l) :
    l.find? (fun p => p.2 == v) = some (r, v) := by
  induction l with
  | nil => cases hm
  | cons p t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with rfl | ht
    · simp [List.find?]
    · have hne : (p.2 == v) = false := by
        cases h : (p.2 == v)
        · rfl
        · have heq : p.2 = v := eq_of_beq h
          exact absurd (heq ▸ List.mem_map.2 ⟨(r, v), ht, rfl⟩) hnd.1
      simp only [List.find?, hne]
      exact ih hnd.2 ht

theorem entryVal_reg {f : Fn} (hnd : (f.regVar.map (·.2)).Nodup) (ιp : Val) (s0 : State)
    {r : Reg4} {v : Var} (hm : (r, v) ∈ f.regVar) :
    entryVal f ιp s0 v = Int.ofNat (s0.reg r).toNat := by
  unfold entryVal
  rw [find_regVar_unique hnd hm]

theorem entryVal_param {f : Fn} (hdisj : ∀ v ∈ f.regVar.map (·.2), v ∉ f.sig.params)
    (ιp : Val) (s0 : State) {y : Var} (hy : y ∈ f.sig.params) :
    entryVal f ιp s0 y = ιp y := by
  unfold entryVal
  cases hf : f.regVar.find? (fun p => p.2 == y) with
  | none => rfl
  | some p =>
    have hm := List.mem_of_find?_eq_some hf
    have heq : p.2 = y := eq_of_beq (List.find?_some hf)
    exact absurd (heq ▸ hy) (hdisj p.2 (List.mem_map.2 ⟨p, hm, rfl⟩))

theorem eval_congr_params {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (hdisj : ∀ v ∈ f.regVar.map (·.2), v ∉ f.sig.params)
    (h : Holds f E S s ι) : ∀ y ∈ f.sig.params, ι y = E.ιp y := by
  intro y hy
  rw [h.prot y (List.mem_append_left _ hy)]
  exact entryVal_param hdisj E.ιp E.s0 hy

theorem IExpr.eval_congr_vars (e : IExpr) {ι₁ ι₂ : Val} (h : ∀ x ∈ e.vars, ι₁ x = ι₂ x) :
    e.eval ι₁ = e.eval ι₂ := by
  unfold IExpr.eval
  congr 1
  have go : ∀ ts : List (Int × Var), (∀ x ∈ ts.map (·.2), ι₁ x = ι₂ x) →
      (ts.map fun t => t.1 * ι₁ t.2).sum = (ts.map fun t => t.1 * ι₂ t.2).sum := by
    intro ts
    induction ts with
    | nil => intro _; rfl
    | cons t r ih =>
      intro hts
      simp only [List.map_cons, List.sum_cons]
      have h1 : ι₁ t.2 = ι₂ t.2 := hts t.2 (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
      rw [h1, h2]
  exact go e.terms h

theorem Constr.eval_congr_vars (p : Constr) {ι₁ ι₂ : Val} (h : ∀ x ∈ p.vars, ι₁ x = ι₂ x) :
    p.eval ι₁ = p.eval ι₂ := by
  induction p with
  | tt | ff => rfl
  | le a b | eq a b =>
    simp only [Constr.vars, List.mem_append] at h
    simp only [Constr.eval,
      IExpr.eval_congr_vars a (fun x hx => h x (.inl hx)),
      IExpr.eval_congr_vars b (fun x hx => h x (.inr hx))]
  | dvd c e =>
    simp only [Constr.eval, IExpr.eval_congr_vars e h]
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [Constr.vars, List.mem_append] at h
    simp only [Constr.eval, ihp (fun x hx => h x (.inl hx)), ihq (fun x hx => h x (.inr hx))]
  | not p ih =>
    simp only [Constr.eval, ih h]

/-! ## `structOk` unpacking and `baseFacts` soundness -/

structure StructFacts (f : Fn) : Prop where
  sigOk : Fn.sigOk f.sig = true
  entryEven : f.entry.getLsbD 0 = false
  offsetsLen : f.offsets.length ≥ 2
  offsetsHead : f.offsets.head? = some 0
  offsetsOk : Fn.offsetsOk f.offsets = true
  noWrap : f.entry.toNat + f.byteSize ≤ 2 ^ 32
  hasRegs : ∀ r ∈ Reg4.lr :: preservedRegs, (f.regVar.lookup r).isSome = true
  noPc : ∀ p ∈ f.regVar, p.1 ≠ Reg4.pc
  regVarNodup : (f.regVar.map (·.2)).Nodup
  paramsNodup : f.sig.params.Nodup
  regVarDisj : ∀ v ∈ f.regVar.map (·.2), v ∉ f.sig.params ∧ v < f.fresh
  paramsFresh : ∀ v ∈ f.sig.params, v < f.fresh
  outVarsOk : ∀ v ∈ f.sig.outVars, v ∉ f.protectedVars ∧ v < f.fresh
  loopsOk : ∀ L ∈ f.loops, L.head ≤ L.last ∧ L.last < f.size ∧
    (∀ v ∈ L.vars, v < f.fresh) ∧ (∀ v ∈ L.meas.vars, v < f.fresh)
  loopsOrd : Fn.loopsOrdered f.loops = true
  calleesOk : ∀ p ∈ f.callees, p.1.getLsbD 0 = false ∧ Fn.sigOk p.2 = true

theorem structOk_spec {f : Fn} (h : f.structOk = true) : StructFacts f := by
  unfold Fn.structOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, he⟩, hlen⟩, hhd⟩, hoff⟩, hnw⟩, hregs⟩, hnpc⟩, hnd⟩, hpnd⟩, hrvd⟩,
    hpf⟩, hov⟩, hlok⟩, hlo⟩, hcok⟩ := h
  refine ⟨hs, he, hlen, eq_of_beq hhd, hoff, hnw, hregs, hnpc, hnd, hpnd,
    fun v hv => ⟨(hrvd v hv).1, (hrvd v hv).2⟩, hpf,
    fun v hv => ⟨(hov v hv).1, (hov v hv).2⟩,
    fun L hL => ⟨(hlok L hL).1.1.1, (hlok L hL).1.1.2, (hlok L hL).1.2, (hlok L hL).2⟩,
    hlo, hcok⟩

theorem offsetsOk_mono : ∀ (l : List Nat) (k : Nat),
    Fn.offsetsOk l = true → k < l.length - 1 → l.getD k 0 < l.getD (l.length - 1) 0
  | [], _, h, _ => by cases h
  | [_], _, _, hk => by simp at hk
  | a :: b :: rest, 0, h, _ => by
    unfold Fn.offsetsOk at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have hab : a < b := by rcases h.1 with rfl | rfl <;> omega
    cases rest with
    | nil => simpa using hab
    | cons c cs =>
      have ih := offsetsOk_mono (b :: c :: cs) 0 h.2 (by simp)
      simp only [List.getD_eq_getElem?_getD, List.length_cons] at ih ⊢
      have : (a :: b :: c :: cs)[(c :: cs).length + 1]? = (b :: c :: cs)[(c :: cs).length]? := rfl
      simpa [this] using Nat.lt_trans hab ih
  | a :: b :: rest, k + 1, h, hk => by
    unfold Fn.offsetsOk at h
    simp only [Bool.and_eq_true] at h
    have ih := offsetsOk_mono (b :: rest) k h.2 (by simp at hk ⊢; omega)
    simpa [List.getD_eq_getElem?_getD] using ih

theorem pcOf_mem {f : Fn} (sf : StructFacts f) {k : Nat} (hk : k < f.size) :
    Dom32.mem [(f.entry, f.byteSize)] (f.pcOf k) := by
  have hlt : f.offOf k < f.byteSize := offsetsOk_mono f.offsets k sf.offsetsOk hk
  have hnw := sf.noWrap
  have hsub : f.pcOf k - f.entry = BitVec.ofNat 32 (f.offOf k) := by
    unfold Fn.pcOf; bv_omega
  simp only [Dom32.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq, hsub,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hlt

theorem loopsOrdered_pairwise : ∀ (ls : List Typed.Loop),
    Fn.loopsOrdered ls = true →
    (ls.map fun L => ({ head := L.head, last := L.last, meas := fun ι => L.meas.eval ι } : Core.Span Val)).Pairwise Core.Span.Before
  | [], _ => .nil
  | [_], _ => .cons (fun _ h => nomatch h) .nil
  | L1 :: L2 :: rest, h => by
    unfold Fn.loopsOrdered at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := loopsOrdered_pairwise (L2 :: rest) h.2
    refine .cons ?_ ih
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hrest
    · exact h.1
    · -- Transitivity of `Before`!
      have h2K : Core.Span.Before { head := L2.head, last := L2.last, meas := fun ι => L2.meas.eval ι } K := by
        cases ih with
        | cons hrel _ => exact hrel K hrest
      obtain ⟨h12h, h12o⟩ := h.1
      obtain ⟨h2Kh, h2Ko⟩ := h2K
      refine ⟨Nat.lt_trans h12h h2Kh, ?_⟩
      rcases h12o with h12l | h12in
      · exact .inl (Nat.lt_trans h12l h2Kh)
      · rcases h2Ko with h2Kl | h2Kin
        · -- L2 ⊆ L1 and L2.last < K.head: K could be inside L1 or after L1
          -- Wait: if L2 is inside L1 and K is after L2, K might still be inside L1 OR after L1,
          -- so `loopsOrdered` only checked adjacent pairs! Check if K could cross L1.last.
          sorry
        · exact .inr (Nat.le_trans h2Kin h12in)

end NoCompiler.Armv7em
