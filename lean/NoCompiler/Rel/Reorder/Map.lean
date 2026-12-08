import NoCompiler.Rel.Reorder.Sum

/-!
# The map summary: a counter loop that fills a buffer

A loop with counter `k` from 0 to `N` that, in iteration `k`, stores the 8-byte word `h(k)` at
`base + 8k` and nothing else (`MapSpec`), checked by exploring one iteration from its head cut
(`MapSpec.check`): back at the head with the counter `k + 1 < N` and the fixed variables kept, or
at the exit with `k + 1 = N`, and in both cases the memory the head's plus that one store. The
term `h` reads memory only outside the buffer `[base, base + 8N)` (checked with `dec` at the
head). Then, from the head with counter 0 (`map_sound`), the run reaches the exit with the
memory that of the head outside the buffer, and the buffer's `i`-th word `h(i)` over the head's
memory (`MapSpec.Mem`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen

/-! ## Terms whose loads are outside a region -/

/-- The loads of a term: their kind and address. -/
def ldsOf : Tm → List (LdOp × Tm)
  | .ld op m a => (op, a) :: (ldsOf m ++ ldsOf a)
  | .rop _ a b | .rwop _ a b | .br _ a b => ldsOf a ++ ldsOf b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => ldsOf a
  | .uf _ a b c | .ite a b c => ldsOf a ++ ldsOf b ++ ldsOf c
  | .st _ m a v => ldsOf m ++ ldsOf a ++ ldsOf v
  | _ => []

/-- `t` is the memory variable `mv`. -/
def isMv (mv : Nat) : Tm → Bool
  | .mvar j => j == mv
  | _ => false

theorem isMv_eq {mv : Nat} : ∀ {t : Tm}, isMv mv t = true → t = .mvar mv
  | .mvar j, h => by simp only [isMv, beq_iff_eq] at h; rw [h]
  | .var _, h | .hv _ _, h | .lit _, h | .rop _ _ _, h | .rwop _ _ _, h | .uop _ _, h
  | .sh _ _ _, h | .shw _ _ _, h | .ld _ _ _, h | .uf _ _ _ _, h | .b2w _, h | .blit _, h
  | .br _ _ _, h | .bnot _, h | .ite _ _ _, h | .st _ _ _ _, h => by cases h

/-- `t` is a word or condition that reads memory only by loads from `mvar mv`. -/
def ldOnly (mv : Nat) : Tm → Bool
  | .ld _ m a => isMv mv m && ldOnly mv a
  | .rop _ a b | .rwop _ a b | .br _ a b => ldOnly mv a && ldOnly mv b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => ldOnly mv a
  | .uf _ a b c | .ite a b c => ldOnly mv a && ldOnly mv b && ldOnly mv c
  | .mvar _ | .st .. => false
  | _ => true

/-- Two valuations that differ only in the memory `mv`, where it agrees at the bytes a term's
    loads read, give the term the same value. -/
theorem eval_agree {mv : Nat} {ρ ρ' : Env} (hw : ρ'.w = ρ.w) (hh : ρ'.h = ρ.h) (hu : ρ'.u = ρ.u) :
    ∀ t : Tm, ldOnly mv t = true →
      (∀ p ∈ ldsOf t, ∀ i, i < p.1.width →
        ρ'.m mv (p.2.W ρ + BitVec.ofNat 64 i) = ρ.m mv (p.2.W ρ + BitVec.ofNat 64 i)) →
      t.eval ρ' = t.eval ρ := by
  intro t
  induction t with
  | var i => intro _ _; simp [Tm.eval, hw]
  | hv => intro _ _; simp [Tm.eval, hh]
  | lit | blit => intro _ _; rfl
  | rop op a b iha ihb =>
    intro ht hl
    simp only [ldOnly, Bool.and_eq_true] at ht
    simp only [Tm.eval]
    rw [iha ht.1 fun p hp => hl p (by simp [ldsOf, hp]),
      ihb ht.2 fun p hp => hl p (by simp [ldsOf, hp])]
  | rwop op a b iha ihb =>
    intro ht hl
    simp only [ldOnly, Bool.and_eq_true] at ht
    simp only [Tm.eval]
    rw [iha ht.1 fun p hp => hl p (by simp [ldsOf, hp]),
      ihb ht.2 fun p hp => hl p (by simp [ldsOf, hp])]
  | br op a b iha ihb =>
    intro ht hl
    simp only [ldOnly, Bool.and_eq_true] at ht
    simp only [Tm.eval]
    rw [iha ht.1 fun p hp => hl p (by simp [ldsOf, hp]),
      ihb ht.2 fun p hp => hl p (by simp [ldsOf, hp])]
  | uop op a iha =>
    intro ht hl
    simp only [Tm.eval]; rw [iha ht fun p hp => hl p (by simp [ldsOf, hp])]
  | sh op a n iha =>
    intro ht hl
    simp only [Tm.eval]; rw [iha ht fun p hp => hl p (by simp [ldsOf, hp])]
  | shw op a n iha =>
    intro ht hl
    simp only [Tm.eval]; rw [iha ht fun p hp => hl p (by simp [ldsOf, hp])]
  | b2w a iha =>
    intro ht hl
    simp only [Tm.eval]; rw [iha ht fun p hp => hl p (by simp [ldsOf, hp])]
  | bnot a iha =>
    intro ht hl
    simp only [Tm.eval]; rw [iha ht fun p hp => hl p (by simp [ldsOf, hp])]
  | uf k a b c iha ihb ihc =>
    intro ht hl
    simp only [ldOnly, Bool.and_eq_true] at ht
    simp only [Tm.eval]
    rw [iha ht.1.1 fun p hp => hl p (by simp [ldsOf, hp]),
      ihb ht.1.2 fun p hp => hl p (by simp [ldsOf, hp]),
      ihc ht.2 fun p hp => hl p (by simp [ldsOf, hp]), hu]
  | ite c a b ihc iha ihb =>
    intro ht hl
    simp only [ldOnly, Bool.and_eq_true] at ht
    simp only [Tm.eval]
    rw [ihc ht.1.1 fun p hp => hl p (by simp [ldsOf, hp]),
      iha ht.1.2 fun p hp => hl p (by simp [ldsOf, hp]),
      ihb ht.2 fun p hp => hl p (by simp [ldsOf, hp])]
  | ld op m a ihm iha =>
    intro ht hl
    simp only [ldOnly, Bool.and_eq_true] at ht
    obtain ⟨hm, ha⟩ := ht
    have hm' := isMv_eq hm
    subst hm'
    have ea := iha ha fun p hp => hl p (by simp [ldsOf, hp])
    simp only [Tm.eval, V.M]
    rw [ea]
    congr 1
    apply loadVal_congr
    apply readLE_congr
    intro i hi
    exact hl (op, a) (by simp [ldsOf]) i hi
  | mvar | st => intro ht; simp [ldOnly] at ht

/-! ## The loop -/

structure MapSpec where
  /-- The loop head (one machine state on both sides, no slots) and exit. -/
  C : Cut
  E : Cut
  /-- The counter (a variable of `C`). -/
  k : Nat
  /-- Variables of `C` every iteration keeps. -/
  fixed : List Nat
  /-- The buffer (over `fixed`, the entry registers). -/
  base : Tm
  /-- The word stored in iteration `k` (over `fixed`, the entry registers, `var k`, loads from
      `mvar C.mem` outside the buffer). -/
  h : Tm
  /-- The bound (over `fixed`, the entry registers). -/
  N : Tm
  fuel : Nat

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (S : MapSpec)

def MapSpec.hd : Word := S.C.pcL

def MapSpec.start : Rel.Side := cutSide false (some S.hd) S.C.regsL S.C.slotsL S.C.mem

def MapSpec.cfg (c : Img) (D : DomT) : Cfg Img DomT :=
  ⟨c, D, I.inDom, [(S.hd, 1), (S.E.pcL, 1)], dec, resolveP dec⟩

/-- Iteration `k`'s address. -/
def MapSpec.addrT : Tm := .rop .add S.base (.rop .mul (.lit 8) (.var S.k))

/-- The memory at a path end: the head's plus the iteration's store. -/
def MapSpec.memOk (o : Rel.Side × Path) : Bool :=
  match o.1.mem with
  | .st w m a v => w == 8 && m == S.start.mem && dec o.2 (eqT a S.addrT) == some true &&
      dec o.2 (eqT v S.h) == some true
  | _ => false

/-- One path end of an iteration. -/
def MapSpec.endOk (o : Rel.Side × Path) : Bool :=
  S.memOk dec o &&
  match o.1.pc with
  | some p =>
    if p == S.hd then
      checkCut I dec S.C [] o.1 o.1 o.2 &&
        pinEq dec S.C o.1 o.2 S.k (.rop .add (.var S.k) (.lit 1)) &&
        S.fixed.all (fun v => pinEq dec S.C o.1 o.2 v (.var v)) &&
        dec o.2 (.br .bltu (.rop .add (.var S.k) (.lit 1)) S.N) == some true
    else if p == S.E.pcL then
      checkCut I dec S.E [] o.1 o.1 o.2 &&
        S.fixed.all (fun v => !S.E.vars.contains v || pinEq dec S.E o.1 o.2 v (.var v)) &&
        dec o.2 (eqT (.rop .add (.var S.k) (.lit 1)) S.N) == some true
    else false
  | none => false

/-- `h`'s loads miss the buffer, under the head's facts (`k < N` among them). -/
def MapSpec.hOut : Bool :=
  let P := factsPath S.C.facts
  (ldsOf S.h).all fun p => (List.range p.1.width).all fun i =>
    dec P (NLemma.leT (.rop .mul (.lit 8) S.N)
      (.rop .sub (.rop .add p.2 (.lit (BitVec.ofNat 64 i))) S.base)) == some true

/-- The loop's check. -/
def MapSpec.check (c : Img) (D : DomT) : Bool :=
  S.C.wf && !S.C.retL && S.C.pcR == S.C.pcL && S.C.regsR == S.C.regsL && S.C.slotsL == [] &&
    S.C.slotsR == [] && S.C.memRight == none && !S.C.baseC && !S.C.baseR && !S.C.keepMemL &&
    S.E.wf && !S.E.retL && S.E.pcR == S.E.pcL && S.E.regsR == S.E.regsL &&
    S.E.slotsR == S.E.slotsL && S.E.memRight == none && S.E.pcL != S.hd &&
    S.C.vars.contains S.k && S.fixed.all S.C.vars.contains && !S.fixed.contains S.k &&
    Tm.within (S.k :: S.fixed) S.C.mem S.h && ldOnly S.C.mem S.h &&
    Tm.within S.fixed S.C.mem S.base && Tm.within S.fixed S.C.mem S.N &&
    ldOnly S.C.mem S.base && (ldsOf S.base).isEmpty && ldOnly S.C.mem S.N && (ldsOf S.N).isEmpty &&
    dec (factsPath S.C.facts) (.br .bltu (.var S.k) S.N) == some true &&
    dec (factsPath S.C.facts) (NLemma.leT S.N (.lit (BitVec.ofNat 64 ((2 ^ 64 - 1) / 8 - 1)))) ==
      some true &&
    S.hOut dec &&
    match explore I (S.cfg I dec c D) S.fuel [] S.start (factsPath S.C.facts) with
    | some outs => outs.all (S.endOk I dec)
    | none => false

end

/-! ## Soundness -/

section
variable {Img DomT : Type} (M : Mach Img DomT) (I : Isa Img DomT) (S : MapSpec)

/-- The word iteration `i` stores, with `ρb`'s fixed variables and memory. -/
def MapSpec.H (ρb : Env) (i : Word) : Word :=
  S.h.W { ρb with w := fun j => if j = S.k then i else ρb.w j }

/-- **The memory after `k` iterations**: `ρb`'s outside the first `k` words of the buffer, which
    hold the words stored. -/
def MapSpec.Mem (ρb : Env) (k : Word) (m : Word → Byte) : Prop :=
  (∀ y, 8 * k.toNat ≤ (y - S.base.W ρb).toNat → m y = ρb.m S.C.mem y) ∧
  (∀ i : Word, i < k → readLE m (S.base.W ρb + 8 * i) 8 = (S.H ρb i).toNat)

/-- A head visit with counter `k`. -/
def MapSpec.Inv (w0 : Nat → Word) (ρb : Env) (k : Word) (u : M.S) : Prop :=
  ∃ ρ : Env, CutHolds (M := M) I.ra S.C ρ (ρ.w I.ra) u u ∧ M.retOk (ρ.w I.ra) ∧ ρ.u = M.uf ∧
    (∀ i, i < 32 → ρ.w i = w0 i) ∧ ρ.w S.k = k ∧ (∀ v ∈ S.fixed, ρ.w v = ρb.w v) ∧
    S.Mem ρb k (ρ.m S.C.mem)

/-- At the exit: `E` holds, its fixed variables those of `ρb`, the memory after `N` iterations. -/
def MapSpec.Exit (w0 : Nat → Word) (ρb : Env) (u : M.S) : Prop :=
  ∃ ρ : Env, CutHolds (M := M) I.ra S.E ρ (ρ.w I.ra) u u ∧ M.retOk (ρ.w I.ra) ∧ ρ.u = M.uf ∧
    (∀ i, i < 32 → ρ.w i = w0 i) ∧ (∀ v ∈ S.fixed, v ∈ S.E.vars → ρ.w v = ρb.w v) ∧
    S.Mem ρb (S.N.W ρb) (M.mem u)

end

/-- A term over `vs` and the entry registers that reads no memory. -/
theorem W_noMem {vs : List Nat} {mv : Nat} {ρ ρ' : Env} {t : Tm} (ht : Tm.within vs mv t = true)
    (hl : ldOnly mv t = true) (hls : ldsOf t = []) (hw : ∀ i, (i < 32 ∨ i ∈ vs) → ρ.w i = ρ'.w i)
    (hu : ρ.u = ρ'.u) : t.W ρ = t.W ρ' := by
  have e1 : t.eval { ρ with m := ρ'.m } = t.eval ρ :=
    eval_agree (ρ := ρ) (ρ' := { ρ with m := ρ'.m }) rfl rfl rfl t hl
      (by intro p hp; rw [hls] at hp; cases hp)
  rw [Tm.W, ← e1, ← Tm.W]
  exact Tm.W_within (ρ := { ρ with m := ρ'.m }) hw rfl hu t ht

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {S : MapSpec}

theorem MapSpec.mem_step {ρb : Env} {k N : Word} {m : Word → Byte} (hm : S.Mem ρb k m)
    (hkN : k < N) (hN : N.toNat ≤ (2 ^ 64 - 1) / 8 - 1) :
    S.Mem ρb (k + 1) (writeLE m (S.base.W ρb + 8 * k) (S.H ρb k).toNat 8) := by
  obtain ⟨h1, h2⟩ := hm
  have hk : k.toNat < N.toNat := hkN
  have hk1 : (k + 1).toNat = k.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have h8k : (8 * k).toNat = 8 * k.toNat := by rw [BitVec.toNat_mul]; simp; omega
  constructor
  · intro y hy
    rw [hk1] at hy
    rw [writeLE_other _ _ _ 8 y (by
      have : y - (S.base.W ρb + 8 * k) = (y - S.base.W ρb) - 8 * k := by bv_omega
      rw [this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h8k]; omega), h8k]; omega)]
    exact h1 y (by omega)
  · intro i hi
    have hi' : i.toNat < k.toNat + 1 := by rw [← hk1]; exact hi
    by_cases hik : i = k
    · subst hik
      have := readLE_writeLE_in m (S.base.W ρb + 8 * i) (S.H ρb i).toNat (w := 8) (k := 0) (n := 8)
        (by omega) (by omega)
      rw [show S.base.W ρb + 8 * i + BitVec.ofNat 64 0 = S.base.W ρb + 8 * i from
        BitVec.add_zero _, Nat.pow_zero, Nat.div_one] at this
      rw [this]
      exact Nat.mod_eq_of_lt (by have := (S.H ρb i).isLt; simpa using this)
    · have hik' : i.toNat < k.toNat := by
        have : i.toNat ≠ k.toNat := fun e => hik (BitVec.eq_of_toNat_eq e)
        omega
      rw [readLE_writeLE_out]
      · exact h2 i (by rw [BitVec.lt_def]; exact hik')
      · intro j hj
        have h8i : (8 * i).toNat = 8 * i.toNat := by rw [BitVec.toNat_mul]; simp; omega
        have : S.base.W ρb + 8 * i + BitVec.ofNat 64 j - (S.base.W ρb + 8 * k) =
            BitVec.ofNat 64 (8 * i.toNat + j) - BitVec.ofNat 64 (8 * k.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add, h8i, h8k]; omega
        rw [this, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        omega

end

end NoCompiler.Rel.Reorder
