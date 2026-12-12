import NoCompiler.Rel.Summary.Sum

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
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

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
  /-- The counter (a variable of `C`), from `k0` (over `fixed`, the entry registers) up. -/
  k : Nat
  k0 : Tm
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
  ⟨c, D, I.inDom, [(S.hd, 1), (S.E.pcL, 1)], dec, resolveP dec, [], [], []⟩

/-- Iteration `k`'s address: word `k - k0` of the buffer. -/
def MapSpec.addrT : Tm := .rop .add S.base (.rop .mul (.lit 8) (.rop .sub (.var S.k) S.k0))

/-- The memory at a path end: the head's plus the iteration's store. -/
def MapSpec.memOk (o : Rel.Side × Path) : Bool :=
  match o.1.mem with
  | .st w m a v => w == 8 && m == S.start.mem && eqUnder dec 4 o.2 a S.addrT &&
      eqUnder dec 4 o.2 v S.h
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

/-- The buffer's end. -/
def MapSpec.endT : Tm := .rop .add S.base (.rop .mul (.lit 8) (.rop .sub S.N S.k0))

/-- `h`'s loads miss the buffer, under the head's facts (`k < N` among them): each byte below
    it or from its end on. -/
def MapSpec.hOut : Bool :=
  let P := factsPath S.C.facts
  (ldsOf S.h).all fun p => (List.range p.1.width).all fun i =>
    let y := Tm.rop .add p.2 (.lit (BitVec.ofNat 64 i))
    dec P (.br .bltu y S.base) == some true || dec P (NLemma.leT S.endT y) == some true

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
    Tm.within S.fixed S.C.mem S.k0 && ldOnly S.C.mem S.k0 && (ldsOf S.k0).isEmpty &&
    dec (factsPath S.C.facts) (.bnot (.br .bltu (.var S.k) S.k0)) == some true &&
    dec (factsPath S.C.facts) (.br .bltu (.var S.k) S.N) == some true &&
    dec (factsPath S.C.facts) (.br .bltu (.rop .sub S.N S.k0)
      (.lit (BitVec.ofNat 64 ((2 ^ 64 - 1) / 8)))) == some true &&
    dec (factsPath S.C.facts) (.br .bltu S.base S.endT) == some true &&
    S.hOut dec &&
    match explore I (S.cfg I dec c D) S.fuel [] S.start (factsPath S.C.facts) with
    | some outs => outs.all (S.endOk I dec)
    | none => false

end

/-! ## Soundness -/

section
variable {Img DomT : Type} (M : Mach Img DomT) (I : Isa Img DomT) (S : MapSpec)

/-- The word the iteration with counter `i` stores, with `ρb`'s fixed variables and memory. -/
def MapSpec.H (ρb : Env) (i : Word) : Word :=
  S.h.W { ρb with w := fun j => if j = S.k then i else ρb.w j }

/-- **The memory after `j` iterations**: `ρb`'s outside the first `j` words of the buffer, which
    hold the words stored. -/
def MapSpec.Mem (ρb : Env) (j : Word) (m : Word → Byte) : Prop :=
  (∀ y, 8 * j.toNat ≤ (y - S.base.W ρb).toNat → m y = ρb.m S.C.mem y) ∧
  (∀ i : Word, i < j → readLE m (S.base.W ρb + 8 * i) 8 = (S.H ρb (S.k0.W ρb + i)).toNat)

/-- Read a word produced by a checked map loop. -/
theorem MapSpec.Mem.loadWord {ρb : Env} {j i : Word} {m : Word → Byte}
    (contents : S.Mem ρb j m) (hi : i < j) :
    loadVal .ld m (S.base.W ρb + 8 * i) = S.H ρb (S.k0.W ρb + i) := by
  change BitVec.ofNat 64 (readLE m (S.base.W ρb + 8 * i) 8) = _
  rw [contents.2 i hi, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The number of iterations. -/
def MapSpec.NN (ρb : Env) : Word := S.N.W ρb - S.k0.W ρb

/-- A head visit after `j` iterations. -/
def MapSpec.Inv (w0 : Nat → Word) (ρb : Env) (j : Word) (u : M.S) : Prop :=
  ∃ ρ : Env, CutHolds (M := M) I.ra S.C ρ (ρ.w I.ra) u u ∧ M.retOk (ρ.w I.ra) ∧ ρ.u = M.uf ∧
    (∀ i, i < 32 → ρ.w i = w0 i) ∧ ρ.w S.k = S.k0.W ρb + j ∧ (∀ v ∈ S.fixed, ρ.w v = ρb.w v) ∧
    S.Mem ρb j (ρ.m S.C.mem)

/-- At the exit: `E` holds, its fixed variables those of `ρb`, the memory after all iterations. -/
def MapSpec.Exit (w0 : Nat → Word) (ρb : Env) (u : M.S) : Prop :=
  ∃ ρ : Env, CutHolds (M := M) I.ra S.E ρ (ρ.w I.ra) u u ∧ M.retOk (ρ.w I.ra) ∧ ρ.u = M.uf ∧
    (∀ i, i < 32 → ρ.w i = w0 i) ∧ (∀ v ∈ S.fixed, v ∈ S.E.vars → ρ.w v = ρb.w v) ∧
    S.Mem ρb (S.NN ρb) (M.mem u)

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

theorem MapSpec.mem_step {ρb : Env} {j N : Word} {m : Word → Byte} (hm : S.Mem ρb j m)
    (hjN : j < N) (hN : N.toNat ≤ (2 ^ 64 - 1) / 8 - 1) :
    S.Mem ρb (j + 1) (writeLE m (S.base.W ρb + 8 * j) (S.H ρb (S.k0.W ρb + j)).toNat 8) := by
  obtain ⟨h1, h2⟩ := hm
  have hk : j.toNat < N.toNat := hjN
  have hk1 : (j + 1).toNat = j.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have h8k : (8 * j).toNat = 8 * j.toNat := by rw [BitVec.toNat_mul]; simp; omega
  constructor
  · intro y hy
    rw [hk1] at hy
    rw [writeLE_other _ _ _ 8 y (by
      have : y - (S.base.W ρb + 8 * j) = (y - S.base.W ρb) - 8 * j := by bv_omega
      rw [this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h8k]; omega), h8k]; omega)]
    exact h1 y (by omega)
  · intro i hi
    have hi' : i.toNat < j.toNat + 1 := by rw [← hk1]; exact hi
    by_cases hik : i = j
    · subst hik
      have := readLE_writeLE_in m (S.base.W ρb + 8 * i) (S.H ρb (S.k0.W ρb + i)).toNat (w := 8)
        (k := 0) (n := 8) (by omega) (by omega)
      rw [show S.base.W ρb + 8 * i + BitVec.ofNat 64 0 = S.base.W ρb + 8 * i from
        BitVec.add_zero _, Nat.pow_zero, Nat.div_one] at this
      rw [this]
      exact Nat.mod_eq_of_lt (by have := (S.H ρb (S.k0.W ρb + i)).isLt; simpa using this)
    · have hik' : i.toNat < j.toNat := by
        have : i.toNat ≠ j.toNat := fun e => hik (BitVec.eq_of_toNat_eq e)
        omega
      rw [readLE_writeLE_out]
      · exact h2 i (by rw [BitVec.lt_def]; exact hik')
      · intro l hl
        have h8i : (8 * i).toNat = 8 * i.toNat := by rw [BitVec.toNat_mul]; simp; omega
        have : S.base.W ρb + 8 * i + BitVec.ofNat 64 l - (S.base.W ρb + 8 * j) =
            BitVec.ofNat 64 (8 * i.toNat + l) - BitVec.ofNat 64 (8 * j.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
        rw [this, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        omega

theorem map_step (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (hck : S.check I dec c D = true) (w0 : Nat → Word) (ρb : Env) (hbu : ρb.u = M.uf)
    (hbw : ∀ i, i < 32 → ρb.w i = w0 i) :
    ∀ j u n sf, S.Inv M I w0 ρb j u → Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        (S.base.W ρb).toNat + 8 * (S.NN ρb).toNat < 2 ^ 64 ∧
        ((j + 1 < S.NN ρb ∧ S.Inv M I w0 ρb (j + 1) u') ∨
          (j + 1 = S.NN ρb ∧ S.Exit M I w0 ρb u')) := by
  intro j u n sf hinv hrun
  unfold MapSpec.check at hck
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true, List.contains_iff_mem, List.isEmpty_iff] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hretL⟩, hpcR⟩, hregsR⟩, hslL⟩, hslR⟩, hmemR⟩, hbC⟩, hbR⟩, hkeep⟩, hEwf⟩, hEret⟩, hEpcR⟩, hEregsR⟩, hEslR⟩, hEmemR⟩, hEh⟩, hkC⟩, hfixC⟩, hkfix⟩, hhw⟩, hhl⟩, hbw'⟩, hNw⟩, hbl⟩, hbls⟩, hNl⟩, hNls⟩, hk0w⟩, hk0l⟩, hk0ls⟩, hk0le⟩, hkN⟩, hNbd⟩, hEnd⟩, hout⟩, hex⟩ := hck
  split at hex
  case h_2 => cases hex
  rename_i outs hexp
  obtain ⟨ρ, hc, hret, huf, hw, hk, hfix, hm⟩ := hinv
  unfold MapSpec.hOut at hout
  simp only [List.all_eq_true, List.mem_range] at hout
  have hpcLo : S.C.pcLo = some S.hd := by simp [Cut.pcLo, hretL, MapSpec.hd]
  have hrep : Rep M I.ra (startEnv (M := M) ρ u u) S.start u := by
    have := (cutSide_rep (M := M) hwf hc rfl).1
    rw [hpcLo] at this; exact this
  let ρs := startEnv (M := M) ρ u u
  have hfacts : (factsPath S.C.facts).Holds ρs := by
    refine factsPath_holds fun f hf => ?_
    have hn : noHv f = true := by
      simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
      exact hwf.1.1.1.1.2 f hf
    have := hc.2.2.2.2.2.2.2.2.2.2 f hf
    show (f.eval ρs).B = true
    rw [show ρs = { ρ with h := fun side r => if side then Gen.regN (M := M) u r else Gen.regN (M := M) u r } from rfl,
      noHv_eval _ f hn]
    exact this
  obtain ⟨o, ho, hpo, u2, m, hr2, hrun2, hlt, hsteps⟩ :=
    explore_sound hI (S.cfg I dec c D) rfl hdec (resolveP_ld hdec) (Gen.callsOk_nil rfl) (ρ := ρs) hret huf S.fuel [] _ _ outs
      hexp u n hrep hfacts (by simp [MapSpec.start, cutSide]) hrun
  have hend := List.all_eq_true.1 hex o ho
  refine ⟨u2, m, hlt, hrun2, hsteps, ?_⟩
  have dB : ∀ t, dec o.2 t = some true → t.B ρs = true := fun t h => hdec ρs o.2 t true h hpo
  have d0 : ∀ t, dec (factsPath S.C.facts) t = some true → t.B ρs = true :=
    fun t h => hdec ρs _ t true h hfacts
  have hvars32 : ∀ (C : Cut), C.wf = true → ∀ i, i < 32 → i ∉ C.vars := fun C hwf i hi hm => by
    simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    have := hwf.1.1.1.1.1.1.1 i hm; omega
  have hρb : ∀ i, (i < 32 ∨ i ∈ S.fixed) → ρs.w i = ρb.w i := fun i hi => by
    rcases hi with hi | hi
    · show ρ.w i = _; rw [hw i hi, hbw i hi]
    · exact hfix i hi
  have hus : ρs.u = ρb.u := by simp [ρs, startEnv, huf, hbu]
  have hNs : S.N.W ρs = S.N.W ρb := W_noMem hNw hNl hNls hρb hus
  have hBs : S.base.W ρs = S.base.W ρb := W_noMem hbw' hbl hbls hρb hus
  have hKs : S.k0.W ρs = S.k0.W ρb := W_noMem hk0w hk0l hk0ls hρb hus
  have hks : (Tm.var S.k).W ρs = S.k0.W ρb + j := hk
  have hkN' : S.k0.W ρb + j < S.N.W ρb := by
    have := d0 _ hkN
    rw [show Tm.br .bltu (.var S.k) S.N = NLemma.ltT (.var S.k) S.N from rfl, NLemma.ltT_B, hNs,
      hks] at this
    exact of_decide_eq_true this
  have hk0le' : S.k0.W ρb ≤ S.k0.W ρb + j := by
    have := d0 _ hk0le
    rw [Tm.B_bnot, show Tm.br .bltu (.var S.k) S.k0 = NLemma.ltT (.var S.k) S.k0 from rfl,
      NLemma.ltT_B, hKs, hks] at this
    simp at this
    rw [BitVec.le_def, BitVec.toNat_add]; exact this
  have hNNW : (Tm.rop .sub S.N S.k0).W ρs = S.NN ρb := by
    show evalR .sub (S.N.W ρs) (S.k0.W ρs) = _; rw [hNs, hKs]; rfl
  have hjN : j < S.NN ρb := by unfold MapSpec.NN; bv_omega
  have hNb : (S.NN ρb).toNat ≤ (2 ^ 64 - 1) / 8 - 1 := by
    have := d0 _ hNbd
    rw [show Tm.br .bltu (.rop .sub S.N S.k0) (.lit (BitVec.ofNat 64 ((2 ^ 64 - 1) / 8))) =
      NLemma.ltT (.rop .sub S.N S.k0) (.lit (BitVec.ofNat 64 ((2 ^ 64 - 1) / 8))) from rfl,
      NLemma.ltT_B, hNNW] at this
    have h := of_decide_eq_true this
    rw [show (Tm.lit (BitVec.ofNat 64 ((2 ^ 64 - 1) / 8))).W ρs = BitVec.ofNat 64 ((2 ^ 64 - 1) / 8)
      from rfl] at h
    have e : (BitVec.ofNat 64 ((2 ^ 64 - 1) / 8)).toNat = (2 ^ 64 - 1) / 8 := by simp
    rw [e] at h
    omega
  have h8N : (8 * S.NN ρb).toNat = 8 * (S.NN ρb).toNat := by
    rw [BitVec.toNat_mul]; simp; omega
  have hEndW : S.endT.W ρs = S.base.W ρb + 8 * S.NN ρb := by
    show evalR .add (S.base.W ρs) (evalR .mul 8 ((Tm.rop .sub S.N S.k0).W ρs)) = _
    rw [hBs, hNNW]; rfl
  have hEndB : (S.base.W ρb).toNat + 8 * (S.NN ρb).toNat < 2 ^ 64 := by
    have := d0 _ hEnd
    rw [show Tm.br .bltu S.base S.endT = NLemma.ltT S.base S.endT from rfl, NLemma.ltT_B, hEndW,
      hBs] at this
    have h := of_decide_eq_true this
    rw [BitVec.toNat_add, h8N] at h
    have := (S.base.W ρb).isLt
    omega
  refine ⟨hEndB, ?_⟩
  -- the stored word
  have hH : S.h.W ρs = S.H ρb (S.k0.W ρb + j) := by
    let ρ0 : Env := { ρs with m := ρb.m }
    have e1 : S.h.eval ρ0 = S.h.eval ρs := by
      apply eval_agree (ρ := ρs) (ρ' := ρ0) rfl rfl rfl S.h hhl
      intro p hp i hi
      have hy : (Tm.rop .add p.2 (.lit (BitVec.ofNat 64 i))).W ρs =
          p.2.W ρs + BitVec.ofNat 64 i := rfl
      show ρb.m S.C.mem _ = ρ.m S.C.mem _
      refine (hm.1 _ ?_).symm
      have hjj : j.toNat < (S.NN ρb).toNat := hjN
      have hbl := (S.base.W ρb).isLt
      rcases Bool.or_eq_true_iff.1 (hout p hp i hi) with hb | ha
      · have := d0 _ (beq_iff_eq.1 hb)
        rw [show Tm.br .bltu (Tm.rop .add p.2 (.lit (BitVec.ofNat 64 i))) S.base =
          NLemma.ltT (Tm.rop .add p.2 (.lit (BitVec.ofNat 64 i))) S.base from rfl, NLemma.ltT_B, hy,
          hBs] at this
        have hyb := of_decide_eq_true this
        generalize p.2.W ρs + BitVec.ofNat 64 i = y at hyb ⊢
        rw [BitVec.toNat_sub]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have := d0 _ (beq_iff_eq.1 ha)
        rw [NLemma.leT_B, hy, hEndW] at this
        have hey := of_decide_eq_true this
        generalize p.2.W ρs + BitVec.ofNat 64 i = y at hey ⊢
        rw [BitVec.toNat_add, h8N, Nat.mod_eq_of_lt hEndB] at hey
        rw [BitVec.toNat_sub, show 2 ^ 64 - (S.base.W ρb).toNat + y.toNat =
          (y.toNat - (S.base.W ρb).toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by have := y.isLt; omega)]
        omega
    rw [Tm.W, ← e1, ← Tm.W]
    unfold MapSpec.H
    apply Tm.W_within (vs := S.k :: S.fixed) (mv := S.C.mem) (ρ := ρ0)
      (ρ' := { ρb with w := fun i => if i = S.k then S.k0.W ρb + j else ρb.w i }) _ rfl
      (by simp [ρ0, hus]) _ hhw
    intro i hi
    by_cases hik : i = S.k
    · subst hik; simp [ρ0, ρs, startEnv, hk]
    · simp only [hik, ite_false]
      rcases hi with hi | hi
      · exact hρb i (Or.inl hi)
      · exact hρb i (Or.inr (by simpa [hik] using hi))
  -- the memory at the end
  have hmo := hend
  unfold MapSpec.endOk at hmo
  rw [Bool.and_eq_true] at hmo
  obtain ⟨hmo, hpc⟩ := hmo
  unfold MapSpec.memOk at hmo
  split at hmo
  case h_2 => cases hmo
  rename_i w mm a v hmeq
  simp only [Bool.and_eq_true, beq_iff_eq] at hmo
  obtain ⟨⟨⟨hw8, hmm⟩, ha⟩, hv⟩ := hmo
  subst hw8; subst hmm
  have haW : a.W ρs = S.base.W ρb + 8 * j := by
    rw [eqUnder_sound hdec 4 _ _ _ ha hpo]
    show evalR .add (S.base.W ρs) (evalR .mul 8 (evalR .sub (ρ.w S.k) (S.k0.W ρs))) = _
    have e : S.k0.W ρb + j - S.k0.W ρb = j := by bv_omega
    rw [hBs, hk, hKs]; show S.base.W ρb + 8 * (S.k0.W ρb + j - S.k0.W ρb) = _; rw [e]
  have hvW : v.W ρs = S.H ρb (S.k0.W ρb + j) := by
    rw [eqUnder_sound hdec 4 _ _ _ hv hpo, hH]
  have hmemE : o.1.mem.M ρs =
      writeLE (ρ.m S.C.mem) (S.base.W ρb + 8 * j) (S.H ρb (S.k0.W ρb + j)).toNat 8 := by
    rw [hmeq]
    show writeLE (S.start.mem.M ρs) (a.W ρs) (v.W ρs).toNat 8 = _
    rw [haW, hvW]
    simp only [MapSpec.start, cutSide, cutMem, hslL, List.foldr_nil]
    rfl
  have hMem := MapSpec.mem_step hm hjN hNb
  rw [← hmemE] at hMem
  split at hpc
  · rename_i p hp
    split at hpc
    · -- back at the head
      rename_i hph
      simp only [beq_iff_eq] at hph
      subst hph
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpc
      obtain ⟨⟨⟨hcut, hpk⟩, hpfix⟩, hlt1⟩ := hpc
      refine Or.inl ⟨?_, ?_⟩
      · have := dB _ hlt1
        rw [show Tm.br .bltu (.rop .add (.var S.k) (.lit 1)) S.N =
          NLemma.ltT (.rop .add (.var S.k) (.lit 1)) S.N from rfl, NLemma.ltT_B, hNs] at this
        have hk1 : (Tm.rop .add (.var S.k) (.lit 1)).W ρs = S.k0.W ρb + j + 1 := by
          show evalR .add (ρ.w S.k) 1 = _; simp [evalR, hk]
        rw [hk1] at this
        have h := of_decide_eq_true this
        unfold MapSpec.NN; bv_omega
      have hpL : o.1.pc = S.C.pcLo := by rw [hp, hpcLo]
      have hpR : o.1.pc = some S.C.pcR := by rw [hp, hpcR]; rfl
      have hch := checkCut_sound hI hdec hcut hr2 hr2 hpL hpR hpo
      let ρ1 := ρs.cutUsing (pin S.C [] o.1 o.1) (S.C.memories o.1 o.1)
      have ew : ∀ i, i < 32 → ρ1.w i = ρ.w i := fun i hi => by
        simp [ρ1, Env.cutUsing, pin_none (hvars32 _ hwf i hi), ρs, startEnv]
      have era := ew I.ra hI.ra_lt
      obtain ⟨ek, hek, hekW⟩ := pinEq_sound hdec hpk hpo
      refine ⟨ρ1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [era]; have : ρs.w I.ra = ρ.w I.ra := rfl; rw [← this]; exact hch
      · rw [era]; exact hret
      · simp [ρ1, Env.cutUsing, ρs, startEnv, huf]
      · intro i hi; rw [ew i hi]; exact hw i hi
      · rw [cutUsing_pin hek, hekW]; show evalR .add (ρ.w S.k) 1 = _
        simp [evalR, hk, BitVec.add_assoc]
      · intro v hv
        obtain ⟨ev, hev, hevW⟩ := pinEq_sound hdec (hpfix v hv) hpo
        rw [cutUsing_pin hev, hevW]; exact hfix v hv
      · have hμ : S.C.memories o.1 o.1 S.C.mem = some o.1.mem := by
          simp [Cut.memories, hmemR, hkeep, Cut.base, hbC, hbR]
        simp only [ρ1, Env.cutUsing, hμ]
        exact hMem
    · split at hpc
      · -- at the exit
        rename_i hph hpe
        simp only [beq_iff_eq] at hpe
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpc
        obtain ⟨⟨hcut, hpfixE⟩, heq⟩ := hpc
        have hkN1 : j + 1 = S.NN ρb := by
          have := dB _ heq
          rw [eqT_B, beq_iff_eq, hNs] at this
          have h : S.k0.W ρb + j + 1 = S.N.W ρb := by
            rw [← this]; show _ = evalR .add (ρ.w S.k) 1; simp [evalR, hk]
          unfold MapSpec.NN; bv_omega
        refine Or.inr ⟨hkN1, ?_⟩
        have hpLo : S.E.pcLo = some S.E.pcL := by simp [Cut.pcLo, hEret]
        have hpL : o.1.pc = S.E.pcLo := by rw [hp, hpLo, hpe]
        have hpR : o.1.pc = some S.E.pcR := by rw [hp, hEpcR, hpe]
        have hch := checkCut_sound hI hdec hcut hr2 hr2 hpL hpR hpo
        let ρ1 := ρs.cutUsing (pin S.E [] o.1 o.1) (S.E.memories o.1 o.1)
        have ew : ∀ i, i < 32 → ρ1.w i = ρ.w i := fun i hi => by
          simp [ρ1, Env.cutUsing, pin_none (hvars32 _ hEwf i hi), ρs, startEnv]
        have era := ew I.ra hI.ra_lt
        refine ⟨ρ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [era]; have : ρs.w I.ra = ρ.w I.ra := rfl; rw [← this]; exact hch
        · rw [era]; exact hret
        · simp [ρ1, Env.cutUsing, ρs, startEnv, huf]
        · intro i hi; rw [ew i hi]; exact hw i hi
        · intro v hv hvE
          have hpv := hpfixE v hv
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hpv
          rcases hpv with hn | hpv
          · simp [hvE] at hn
          obtain ⟨ev, hev, hevW⟩ := pinEq_sound hdec hpv hpo
          rw [cutUsing_pin hev, hevW]; exact hfix v hv
        · rw [hr2.2.2.2.2.1, ← hkN1]
          exact hMem
      · cases hpc
  · cases hpc


/-- **The map summary.** From a head visit after `k < NN` iterations, the run reaches the exit,
    with the memory after `NN` iterations. -/
theorem map_sound (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (hck : S.check I dec c D = true) (w0 : Nat → Word) (ρb : Env) (hbu : ρb.u = M.uf)
    (hbw : ∀ i, i < 32 → ρb.w i = w0 i) :
    ∀ r k u n sf, r = (S.NN ρb).toNat - k.toNat → k < S.NN ρb → S.Inv M I w0 ρb k u →
      Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧ S.Exit M I w0 ρb u' ∧
        (S.base.W ρb).toNat + 8 * (S.NN ρb).toNat < 2 ^ 64 := by
  intro r
  induction r with
  | zero =>
    intro k u n sf hr hk _ _
    rw [BitVec.lt_def] at hk; omega
  | succ r ih =>
    intro k u n sf hr hk hinv hrun
    obtain ⟨u1, m1, hm1, hrun1, hst1, hB, hcase⟩ := map_step hI hdec hck w0 ρb hbu hbw k u n sf hinv hrun
    have hkN := hk
    rw [BitVec.lt_def] at hkN
    have hk1 : (k + 1).toNat = k.toNat + 1 := by
      rw [BitVec.toNat_add]; have := (S.NN ρb).isLt; simp; omega
    rcases hcase with ⟨hlt, hinv1⟩ | ⟨_, hex⟩
    · have hr' : r = (S.NN ρb).toNat - (k + 1).toNat := by rw [hk1]; omega
      obtain ⟨u', m, hm, hrun', hst', hex'⟩ := ih (k + 1) u1 m1 sf hr' hlt hinv1 hrun1
      exact ⟨u', m, by omega, hrun', hst1.trans hst', hex'⟩
    · exact ⟨u1, m1, hm1, hrun1, hst1, hex, hB⟩

end

end NoCompiler.Rel.Reorder
