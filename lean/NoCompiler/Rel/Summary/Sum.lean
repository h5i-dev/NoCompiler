import NoCompiler.Rel.Reorder.Unit

/-!
The sum summary of a counter loop (any ISA of the generic checker).

A loop with a head cut `C` (one machine state on both of its sides, no slots) and an exit cut
`E`. The head pins a counter variable `k`, an accumulator variable `a` and the variables `fixed`.
One exploration from the head (cuts at the head and the exit, one visit each) must end, on every
path:

* back at the head, with no store (the memory term unchanged), the cut re-established with
  `k' = k + 1 < N`, every fixed variable unchanged and `a' = a + g`; or
* at the exit, with `E` established, `E`'s variable `s` equal to `a + g` and `k + 1 = N`.

`g` and `N` are terms over the fixed variables, the entry registers, `var k` (for `g`) and the
head's memory variable: what one iteration adds, and the bound.

Then from a head visit with counter `k₀ < N`, the run reaches the exit with
`s = a₀ + Σ_{i < N − k₀} g[k := k₀ + i]` (`sum_sound`). The sum is over the values `g` takes with
the head visit's fixed variables and memory, so a later step may relate it to a closed form
(hand lemmas: two loops' sums of the same terms in different shapes).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

/-! ## Terms over given variables -/

/-- `t` reads only the word variables `vs` and the entry registers, the memory variable `mv`,
    no start registers and no stores. -/
def Tm.within (vs : List Nat) (mv : Nat) : Tm → Bool
  | .var i => decide (i < 32) || vs.contains i
  | .hv _ _ => false
  | .lit _ => true
  | .rop _ a b | .rwop _ a b | .br _ a b => Tm.within vs mv a && Tm.within vs mv b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => Tm.within vs mv a
  | .ld _ m a => Tm.within vs mv m && Tm.within vs mv a
  | .uf _ a b c | .ite a b c => Tm.within vs mv a && Tm.within vs mv b && Tm.within vs mv c
  | .blit _ => true
  | .mvar j => j == mv
  | .st .. => false

/-- Two valuations that agree on what `t` may read evaluate it alike. -/
theorem Tm.eval_within {vs : List Nat} {mv : Nat} {ρ ρ' : Env}
    (hw : ∀ i, (i < 32 ∨ i ∈ vs) → ρ.w i = ρ'.w i) (hm : ρ.m mv = ρ'.m mv) (hu : ρ.u = ρ'.u) :
    ∀ t : Tm, Tm.within vs mv t = true → t.eval ρ = t.eval ρ'
  | .var i, h => by
    simp only [Tm.within, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    simp only [Tm.eval, hw i h]
  | .hv _ _, h => by simp [Tm.within] at h
  | .lit _, _ => rfl
  | .rop _ a b, h | .rwop _ a b, h | .br _ a b, h => by
    simp only [Tm.within, Bool.and_eq_true] at h
    simp only [Tm.eval, Tm.eval_within hw hm hu a h.1, Tm.eval_within hw hm hu b h.2]
  | .uop _ a, h | .sh _ a _, h | .shw _ a _, h | .b2w a, h | .bnot a, h => by
    simp only [Tm.within] at h
    simp only [Tm.eval, Tm.eval_within hw hm hu a h]
  | .ld _ m a, h => by
    simp only [Tm.within, Bool.and_eq_true] at h
    simp only [Tm.eval, Tm.eval_within hw hm hu m h.1, Tm.eval_within hw hm hu a h.2]
  | .uf _ a b c, h => by
    simp only [Tm.within, Bool.and_eq_true] at h
    simp only [Tm.eval, Tm.eval_within hw hm hu a h.1.1, Tm.eval_within hw hm hu b h.1.2,
      Tm.eval_within hw hm hu c h.2, hu]
  | .ite c a b, h => by
    simp only [Tm.within, Bool.and_eq_true] at h
    simp only [Tm.eval, Tm.eval_within hw hm hu c h.1.1, Tm.eval_within hw hm hu a h.1.2,
      Tm.eval_within hw hm hu b h.2]
  | .blit _, _ => rfl
  | .mvar j, h => by
    simp only [Tm.within, beq_iff_eq] at h
    subst h; simp only [Tm.eval, hm]
  | .st .., h => by simp [Tm.within] at h

theorem Tm.W_within {vs : List Nat} {mv : Nat} {ρ ρ' : Env}
    (hw : ∀ i, (i < 32 ∨ i ∈ vs) → ρ.w i = ρ'.w i) (hm : ρ.m mv = ρ'.m mv) (hu : ρ.u = ρ'.u)
    (t : Tm) (h : Tm.within vs mv t = true) : t.W ρ = t.W ρ' := by
  simp only [Tm.W, Tm.eval_within hw hm hu t h]

/-! ## The loop and its check -/

/-- What the certificate gives for one counter loop. -/
structure SumSpec where
  /-- The loop head (one machine state on both sides, no slots). -/
  C : Cut
  /-- The loop exit. -/
  E : Cut
  /-- The counter, the accumulator (variables of `C`) and the result (a variable of `E`). -/
  k : Nat
  a : Nat
  s : Nat
  /-- Variables of `C` every iteration keeps. -/
  fixed : List Nat
  /-- What one iteration adds (over `fixed`, the entry registers, `var k`, `mvar C.mem`). -/
  g : Tm
  /-- The bound (over `fixed`, the entry registers, `mvar C.mem`). -/
  N : Tm
  fuel : Nat
  /-- The accumulator is updated with `addw` (32-bit, sign-extended) instead of `add`. -/
  w32 : Bool := false

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (S : SumSpec)

def SumSpec.h : Word := S.C.pcL

/-- The accumulator's update term (`addw x g` in the symbolic executor's normal form
    `addw (x + g) 0`). -/
def SumSpec.updT (x : Tm) : Tm :=
  if S.w32 then .rwop .addw (.rop .add x S.g) (.lit 0) else .rop .add x S.g

def SumSpec.start : Rel.Side := cutSide false (some S.h) S.C.regsL S.C.slotsL S.C.mem

def SumSpec.cfg (c : Img) (D : DomT) : Cfg Img DomT :=
  ⟨c, D, I.inDom, [(S.h, 1), (S.E.pcL, 1)], dec, resolveP dec, [], [], []⟩

/-- At a path end, the variable `v` of `C` is pinned to a value equal to `t` (decided on the
    normal form: the explored value and the declared update are built differently). -/
def pinEq (C : Cut) (σ : Rel.Side) (P : Path) (v : Nat) (t : Tm) : Bool :=
  match pin C [] σ σ v with
  | some e => dec P (norm (eqT e t)) == some true
  | none => false

/-- One path end of an iteration. -/
def SumSpec.endOk (o : Rel.Side × Path) : Bool :=
  match o.1.pc with
  | some p =>
    if p == S.h then
      o.1.mem == S.start.mem && checkCut I dec S.C [] o.1 o.1 o.2 &&
        pinEq dec S.C o.1 o.2 S.k (.rop .add (.var S.k) (.lit 1)) &&
        S.fixed.all (fun v => pinEq dec S.C o.1 o.2 v (.var v)) &&
        pinEq dec S.C o.1 o.2 S.a (S.updT (.var S.a)) &&
        dec o.2 (.br .bltu (.rop .add (.var S.k) (.lit 1)) S.N) == some true
    else if p == S.E.pcL then
      o.1.mem == S.start.mem && checkCut I dec S.E [] o.1 o.1 o.2 &&
        pinEq dec S.E o.1 o.2 S.s (S.updT (.var S.a)) &&
        S.fixed.all (fun v => !S.E.vars.contains v || pinEq dec S.E o.1 o.2 v (.var v)) &&
        dec o.2 (eqT (.rop .add (.var S.k) (.lit 1)) S.N) == some true
    else false
  | none => false

/-- The loop's check. -/
def SumSpec.check (c : Img) (D : DomT) : Bool :=
  S.C.wf && !S.C.retL && S.C.pcR == S.C.pcL && S.C.regsR == S.C.regsL && S.C.slotsL == [] &&
    S.C.slotsR == [] && S.C.memRight == none && !S.C.baseC && !S.C.baseR && !S.C.keepMemL &&
    S.E.wf && !S.E.retL && S.E.pcR == S.E.pcL && S.E.regsR == S.E.regsL &&
    S.E.slotsR == S.E.slotsL && S.E.memRight == none && S.E.pcL != S.h &&
    S.C.vars.contains S.k && S.C.vars.contains S.a && S.fixed.all S.C.vars.contains &&
    S.E.vars.contains S.s && !S.fixed.contains S.k && !S.fixed.contains S.a && S.a != S.k &&
    Tm.within (S.k :: S.fixed) S.C.mem S.g && Tm.within S.fixed S.C.mem S.N &&
    match explore I (S.cfg I dec c D) S.fuel [] S.start (factsPath S.C.facts) with
    | some outs => outs.all (S.endOk I dec)
    | none => false

end

/-! ## Soundness -/

section
variable {Img DomT : Type} (M : Mach Img DomT) (I : Isa Img DomT) (S : SumSpec)

/-- A head visit: the cut holds with counter `k` and accumulator `A`; the fixed variables and the
    memory are those of `ρb`; the entry registers `w0`. -/
def SumSpec.Inv (w0 : Nat → Word) (ρb : Env) (k A : Word) (u : M.S) : Prop :=
  ∃ ρ : Env, CutHolds (M := M) I.ra S.C ρ (ρ.w I.ra) u u ∧ M.retOk (ρ.w I.ra) ∧ ρ.u = M.uf ∧
    (∀ i, i < 32 → ρ.w i = w0 i) ∧ ρ.w S.k = k ∧ ρ.w S.a = A ∧
    (∀ v ∈ S.fixed, ρ.w v = ρb.w v) ∧ ρ.m S.C.mem = ρb.m S.C.mem

/-- At the exit: `E` holds with result `x`, its fixed variables those of `ρb`, and the memory
    that of the head (`ρb`'s). -/
def SumSpec.Exit (w0 : Nat → Word) (ρb : Env) (x : Word) (u : M.S) : Prop :=
  ∃ ρ : Env, CutHolds (M := M) I.ra S.E ρ (ρ.w I.ra) u u ∧ M.retOk (ρ.w I.ra) ∧ ρ.u = M.uf ∧
    (∀ i, i < 32 → ρ.w i = w0 i) ∧ ρ.w S.s = x ∧
    (∀ v ∈ S.fixed, v ∈ S.E.vars → ρ.w v = ρb.w v) ∧ M.mem u = ρb.m S.C.mem

/-- The term `g` at counter value `c`, with `ρb`'s fixed variables and memory. -/
def SumSpec.G (ρb : Env) (c : Word) : Word :=
  S.g.W { ρb with w := fun i => if i = S.k then c else ρb.w i }

/-- The accumulator's update on values. -/
def SumSpec.op (x y : Word) : Word := if S.w32 then evalRW .addw x y else x + y

theorem addw_norm (x y : Word) : evalRW .addw (x + y) 0 = evalRW .addw x y := by
  simp only [evalRW, w32]
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp

theorem SumSpec.updT_W (ρ : Env) (a : Nat) : (S.updT (.var a)).W ρ = S.op (ρ.w a) (S.g.W ρ) := by
  unfold SumSpec.updT SumSpec.op
  cases S.w32
  · rfl
  · show evalRW .addw (evalR .add (ρ.w a) (S.g.W ρ)) 0 = _
    rw [show evalR .add (ρ.w a) (S.g.W ρ) = ρ.w a + S.g.W ρ from rfl, addw_norm]; rfl

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {S : SumSpec}

theorem pinEq_sound (hdec : DecSound dec) {C : Cut} {σ : Rel.Side} {P : Path} {v : Nat} {t : Tm}
    (h : pinEq dec C σ P v t = true) {ρ : Env} (hP : P.Holds ρ) :
    ∃ e, pin C [] σ σ v = some e ∧ e.W ρ = t.W ρ := by
  unfold pinEq at h
  split at h
  · rename_i e he
    refine ⟨e, he, ?_⟩
    have := hdec ρ P _ true (by simpa using h) hP
    rw [norm_B, eqT_B, beq_iff_eq] at this
    exact this
  · cases h

theorem cutUsing_pin {ρ : Env} {θ μ : Nat → Option Tm} {v : Nat} {e : Tm} (h : θ v = some e) :
    (ρ.cutUsing θ μ).w v = e.W ρ := by
  simp [Env.cutUsing, h]

/-- **One iteration.** -/
theorem sum_step (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (hck : S.check I dec c D = true) (w0 : Nat → Word) (ρb : Env) (hbu : ρb.u = M.uf)
    (hbw : ∀ i, i < 32 → ρb.w i = w0 i) :
    ∀ k A u n sf, S.Inv M I w0 ρb k A u → Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        ((k + 1 < S.N.W ρb ∧ S.Inv M I w0 ρb (k + 1) (S.op A (S.G ρb k)) u') ∨
          (k + 1 = S.N.W ρb ∧ S.Exit M I w0 ρb (S.op A (S.G ρb k)) u')) := by
  intro k A u n sf hinv hrun
  unfold SumSpec.check at hck
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true, List.contains_iff_mem] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hretL⟩, hpcR⟩, hregsR⟩, hslL⟩, hslR⟩, hmemR⟩, hbC⟩, hbR⟩,
    hkeep⟩, hEwf⟩, hEret⟩, hEpcR⟩, hEregsR⟩, hEslR⟩, hEmemR⟩, hEh⟩, hkC⟩, haC⟩, hfixC⟩, hsE⟩,
    hkfix⟩, hafix⟩, hak⟩, hgw⟩, hNw⟩, hex⟩ := hck
  split at hex
  case h_2 => cases hex
  rename_i outs hexp
  obtain ⟨ρ, hc, hret, huf, hw, hk, hA, hfix, hm⟩ := hinv
  have hpcLo : S.C.pcLo = some S.h := by simp [Cut.pcLo, hretL, SumSpec.h]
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
      hexp u n hrep hfacts (by simp [SumSpec.start, cutSide]) hrun
  have hend := List.all_eq_true.1 hex o ho
  refine ⟨u2, m, hlt, hrun2, hsteps, ?_⟩
  have dB : ∀ t, dec o.2 t = some true → t.B ρs = true := fun t h => hdec ρs o.2 t true h hpo
  -- `g` and `N` at this visit
  have hvars32 : ∀ (C : Cut), C.wf = true → ∀ i, i < 32 → i ∉ C.vars := fun C hwf i hi hm => by
    simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    have := hwf.1.1.1.1.1.1.1 i hm; omega
  have hρb : ∀ i, (i < 32 ∨ i ∈ S.fixed) → ρs.w i = ρb.w i := fun i hi => by
    rcases hi with hi | hi
    · show ρ.w i = _; rw [hw i hi, hbw i hi]
    · exact hfix i hi
  have hgG : S.g.W ρs = S.G ρb k := by
    unfold SumSpec.G
    have hm' : ρs.m S.C.mem = ρb.m S.C.mem := hm
    apply Tm.W_within (vs := S.k :: S.fixed) (mv := S.C.mem)
      (ρ' := { ρb with w := fun i => if i = S.k then k else ρb.w i }) _ hm'
      (by simp [ρs, startEnv, huf, hbu]) _ hgw
    intro i hi
    by_cases hik : i = S.k
    · subst hik; simp [ρs, startEnv, hk]
    · simp only [hik, if_false]
      rcases hi with hi | hi
      · exact hρb i (Or.inl hi)
      · exact hρb i (Or.inr (by simpa [hik] using hi))
  have hNb : S.N.W ρs = S.N.W ρb :=
    Tm.W_within (vs := S.fixed) (mv := S.C.mem) hρb (show ρs.m S.C.mem = ρb.m S.C.mem from hm)
      (by simp [ρs, startEnv, huf, hbu]) _ hNw
  unfold SumSpec.endOk at hend
  split at hend
  · rename_i p hp
    split at hend
    · -- back at the head
      rename_i hph
      simp only [beq_iff_eq] at hph
      subst hph
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hend
      obtain ⟨⟨⟨⟨⟨hmem, hcut⟩, hpk⟩, hpfix⟩, hpa⟩, hlt1⟩ := hend
      refine Or.inl ⟨?_, ?_⟩
      · have := dB _ hlt1
        rw [show Tm.br .bltu (.rop .add (.var S.k) (.lit 1)) S.N =
          NLemma.ltT (.rop .add (.var S.k) (.lit 1)) S.N from rfl, NLemma.ltT_B, hNb] at this
        have hk1 : (Tm.rop .add (.var S.k) (.lit 1)).W ρs = k + 1 := by
          show evalR .add (ρ.w S.k) 1 = _; simp [evalR, hk]
        rw [hk1] at this
        simpa [BitVec.lt_def] using this
      have hpL : o.1.pc = S.C.pcLo := by rw [hp, hpcLo]
      have hpR : o.1.pc = some S.C.pcR := by rw [hp, hpcR]; rfl
      have hch := checkCut_sound hI hdec hcut hr2 hr2 hpL hpR hpo
      let ρ1 := ρs.cutUsing (pin S.C [] o.1 o.1) (S.C.memories o.1 o.1)
      have ew : ∀ i, i < 32 → ρ1.w i = ρ.w i := fun i hi => by
        simp [ρ1, Env.cutUsing, pin_none (hvars32 _ hwf i hi), ρs, startEnv]
      have era := ew I.ra hI.ra_lt
      obtain ⟨ek, hek, hekW⟩ := pinEq_sound hdec hpk hpo
      obtain ⟨ea, hea, heaW⟩ := pinEq_sound hdec hpa hpo
      refine ⟨ρ1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [era]; have : ρs.w I.ra = ρ.w I.ra := rfl; rw [← this]; exact hch
      · rw [era]; exact hret
      · simp [ρ1, Env.cutUsing, ρs, startEnv, huf]
      · intro i hi; rw [ew i hi]; exact hw i hi
      · rw [cutUsing_pin hek, hekW]; show evalR .add (ρ.w S.k) 1 = _; simp [evalR, hk]
      · rw [cutUsing_pin hea, heaW, SumSpec.updT_W]
        show S.op (ρ.w S.a) _ = _; rw [hA, hgG]
      · intro v hv
        obtain ⟨ev, hev, hevW⟩ := pinEq_sound hdec (hpfix v hv) hpo
        rw [cutUsing_pin hev, hevW]; exact hfix v hv
      · -- the memory variable is bound to the unchanged memory
        have hμ : S.C.memories o.1 o.1 S.C.mem = some (Tm.mvar S.C.mem) := by
          simp only [Cut.memories, hmemR, hkeep, Cut.base, hbC, hbR, hmem]
          simp [SumSpec.start, cutSide, cutMem, hslL]
        simp only [ρ1, Env.cutUsing, hμ]
        exact hm
    · split at hend
      · -- at the exit
        rename_i hph hpe
        simp only [beq_iff_eq] at hpe
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hend
        obtain ⟨⟨⟨⟨hmem, hcut⟩, hps⟩, hpfixE⟩, heq⟩ := hend
        refine Or.inr ⟨?_, ?_⟩
        · have := dB _ heq
          rw [eqT_B, beq_iff_eq, hNb] at this
          rw [← this]; show _ = evalR .add (ρ.w S.k) 1; simp [evalR, hk]
        have hpLo : S.E.pcLo = some S.E.pcL := by simp [Cut.pcLo, hEret]
        have hpL : o.1.pc = S.E.pcLo := by rw [hp, hpLo, hpe]
        have hpR : o.1.pc = some S.E.pcR := by rw [hp, hEpcR, hpe]
        have hch := checkCut_sound hI hdec hcut hr2 hr2 hpL hpR hpo
        let ρ1 := ρs.cutUsing (pin S.E [] o.1 o.1) (S.E.memories o.1 o.1)
        have ew : ∀ i, i < 32 → ρ1.w i = ρ.w i := fun i hi => by
          simp [ρ1, Env.cutUsing, pin_none (hvars32 _ hEwf i hi), ρs, startEnv]
        have era := ew I.ra hI.ra_lt
        obtain ⟨es, hes, hesW⟩ := pinEq_sound hdec hps hpo
        refine ⟨ρ1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [era]; have : ρs.w I.ra = ρ.w I.ra := rfl; rw [← this]; exact hch
        · rw [era]; exact hret
        · simp [ρ1, Env.cutUsing, ρs, startEnv, huf]
        · intro i hi; rw [ew i hi]; exact hw i hi
        · rw [cutUsing_pin hes, hesW, SumSpec.updT_W]
          show S.op (ρ.w S.a) _ = _; rw [hA, hgG]
        · intro v hv hvE
          have hpv := hpfixE v hv
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hpv
          rcases hpv with hn | hpv
          · simp [hvE] at hn
          obtain ⟨ev, hev, hevW⟩ := pinEq_sound hdec hpv hpo
          rw [cutUsing_pin hev, hevW]; exact hfix v hv
        · rw [hr2.2.2.2.2.1, hmem]
          show (S.start.mem).M ρs = _
          simp only [SumSpec.start, cutSide, cutMem, hslL, List.foldr_nil]
          exact hm
      · cases hend
  · cases hend

/-- Lift the checked machine update to a specified accumulator at each counter.
    Only the one-iteration equation is supplied by the model. -/
theorem sum_step_model (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (hck : S.check I dec c D = true) (w0 : Nat → Word) (ρb : Env) (hbu : ρb.u = M.uf)
    (hbw : ∀ i, i < 32 → ρb.w i = w0 i) (acc : Nat → Word)
    (update : ∀ k : Word, k < S.N.W ρb →
      S.op (acc k.toNat) (S.G ρb k) = acc (k.toNat + 1))
    {k : Word} (within : k < S.N.W ρb) {u sf : M.S} {n : Nat}
    (inv : S.Inv M I w0 ρb k (acc k.toNat) u)
    (run : Core.Run.N (M.step c) (M.inD D) n u sf) :
    ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
      Core.Steps (M.step c) (M.inD D) u u' ∧
      ((k + 1 < S.N.W ρb ∧ S.Inv M I w0 ρb (k + 1) (acc (k + 1).toNat) u') ∨
        (k + 1 = S.N.W ρb ∧ S.Exit M I w0 ρb (acc (S.N.W ρb).toNat) u')) := by
  obtain ⟨u', m, hm, rest, steps, next⟩ :=
    sum_step hI hdec hck w0 ρb hbu hbw k (acc k.toNat) u n sf inv run
  have noWrap : (k + 1).toNat = k.toNat + 1 := by
    rw [BitVec.lt_def] at within
    rw [BitVec.toNat_add]
    have bound := (S.N.W ρb).isLt
    change (k.toNat + 1) % (2 ^ 64) = k.toNat + 1
    omega
  rw [update k within, ← noWrap] at next
  refine ⟨u', m, hm, rest, steps, next.imp id ?_⟩
  rintro ⟨last, exit⟩
  exact ⟨last, last ▸ exit⟩

/-- A finished machine run establishes the model at the exit, by preserving
    the model at every visit. -/
theorem sum_model_sound (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (hck : S.check I dec c D = true) (w0 : Nat → Word) (ρb : Env) (hbu : ρb.u = M.uf)
    (hbw : ∀ i, i < 32 → ρb.w i = w0 i) (acc : Nat → Word)
    (update : ∀ k : Word, k < S.N.W ρb →
      S.op (acc k.toNat) (S.G ρb k) = acc (k.toNat + 1)) :
    ∀ n k u sf, k < S.N.W ρb → S.Inv M I w0 ρb k (acc k.toNat) u →
      Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        S.Exit M I w0 ρb (acc (S.N.W ρb).toNat) u' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k u sf hk inv run
    obtain ⟨u', m, hm, rest, steps, next⟩ :=
      sum_step_model hI hdec hck w0 ρb hbu hbw acc update hk inv run
    rcases next with ⟨lt, inv'⟩ | ⟨_, exit⟩
    · obtain ⟨v, j, hj, rest', steps', exit⟩ := ih m hm _ _ _ lt inv' rest
      exact ⟨v, j, Nat.lt_trans hj hm, rest', steps.trans steps', exit⟩
    · exact ⟨u', m, hm, rest, steps, exit⟩

/-- `Σ_{i<n} f i` over words. -/
def wsum (f : Nat → Word) : Nat → Word
  | 0 => 0
  | n + 1 => f 0 + wsum (fun i => f (i + 1)) n

/-- `A` updated with `f 0`, …, `f (n − 1)` by `op`. -/
def wfold (op : Word → Word → Word) (A : Word) (f : Nat → Word) : Nat → Word
  | 0 => A
  | n + 1 => wfold op (op A (f 0)) (fun i => f (i + 1)) n

/-- With `add`: `A + Σ`. -/
theorem wfold_add : ∀ (n : Nat) (A : Word) (f : Nat → Word), wfold (· + ·) A f n = A + wsum f n
  | 0, A, f => by simp [wfold, wsum]
  | n + 1, A, f => by
    simp only [wfold, wsum, wfold_add n, BitVec.add_assoc]

theorem setWidth_signExtend32 (z : BitVec 32) : (z.signExtend 64).setWidth 32 = z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

/-- `Σ_{i<n}` of the low 32 bits. -/
def wsum32 (f : Nat → Word) : Nat → BitVec 32
  | 0 => 0
  | n + 1 => (f 0).setWidth 32 + wsum32 (fun i => f (i + 1)) n

/-- With `addw` (at least one step): the sign extension of the 32-bit sum. -/
theorem wfold_addw : ∀ (n : Nat) (A : Word) (f : Nat → Word),
    wfold (evalRW .addw) A f (n + 1) = (A.setWidth 32 + wsum32 f (n + 1)).signExtend 64
  | 0, A, f => by simp [wfold, wsum32, evalRW, w32]
  | n + 1, A, f => by
    rw [wfold, wfold_addw n]
    simp only [evalRW, w32, setWidth_signExtend32, wsum32, BitVec.add_assoc]

/-- **The sum summary.** From a head visit with counter `k < N`, the run reaches the exit with
    `E`'s variable `s` equal to `A + Σ_{i < N − k} g[k := k + i]`. -/
theorem sum_sound (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (hck : S.check I dec c D = true) (w0 : Nat → Word) (ρb : Env) (hbu : ρb.u = M.uf)
    (hbw : ∀ i, i < 32 → ρb.w i = w0 i) :
    ∀ r k A u n sf, r = (S.N.W ρb).toNat - k.toNat → k < S.N.W ρb → S.Inv M I w0 ρb k A u →
      Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        S.Exit M I w0 ρb (wfold S.op A (fun i => S.G ρb (k + BitVec.ofNat 64 i)) r) u' := by
  intro r
  induction r with
  | zero =>
    intro k A u n sf hr hk _ _
    rw [BitVec.lt_def] at hk; omega
  | succ r ih =>
    intro k A u n sf hr hk hinv hrun
    obtain ⟨u1, m1, hm1, hrun1, hst1, hcase⟩ := sum_step hI hdec hck w0 ρb hbu hbw k A u n sf hinv hrun
    have hkN := hk
    rw [BitVec.lt_def] at hkN
    have hk1 : (k + 1).toNat = k.toNat + 1 := by
      rw [BitVec.toNat_add]; have := (S.N.W ρb).isLt; simp; omega
    rcases hcase with ⟨hlt, hinv1⟩ | ⟨heq, hex⟩
    · have hr' : r = (S.N.W ρb).toNat - (k + 1).toNat := by rw [hk1]; omega
      obtain ⟨u', m, hm, hrun', hst', hex'⟩ := ih (k + 1) _ u1 m1 sf hr' hlt hinv1 hrun1
      refine ⟨u', m, by omega, hrun', hst1.trans hst', ?_⟩
      have : wfold S.op (S.op A (S.G ρb k)) (fun i => S.G ρb (k + 1 + BitVec.ofNat 64 i)) r =
          wfold S.op A (fun i => S.G ρb (k + BitVec.ofNat 64 i)) (r + 1) := by
        simp only [wfold, BitVec.add_zero, BitVec.ofNat_add, BitVec.add_assoc]
        congr 1
        funext i
        rw [BitVec.add_comm 1]; rfl
      rw [← this]; exact hex'
    · have hr0 : r = 0 := by
        have := congrArg BitVec.toNat heq; rw [hk1] at this; omega
      subst hr0
      refine ⟨u1, m1, hm1, hrun1, hst1, ?_⟩
      simpa [wfold] using hex

end

end NoCompiler.Rel.Reorder
