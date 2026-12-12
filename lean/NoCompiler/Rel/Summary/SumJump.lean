import NoCompiler.Rel.Summary.Sum

/-!
# Jumps: a counter loop inside a unit, passed by its summary

A unit's exploration that reaches the head of an inner counter loop (a `SumSpec`, checked on its
own: Rel/Reorder/Sum.lean) does not explore the loop. It checks the loop's head cut at the
explored state (`jumpOk`) and continues from the loop's exit (`cont`): the exit cut's registers,
its fixed variables replaced by the terms they have at the head, its result by a fresh variable,
the other registers by fresh variables, and the head's memory (the loop stores nothing).

The fresh variables of the `d`-th jump along a path start at `fb d`: the result at `fb d`, the
exit state's register `r` at `fb d + 1 + r`. Everything explored before the jump is below
`fb d` (checked), so the valuation that also gives the fresh variables (`jump_sound`) agrees
with the one before on it. What the result is (`Fact`: the fold of the loop's term from the
head's counter to the bound) holds of that valuation.
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

/-- The first fresh variable of the `d`-th jump on a path (its result). -/
def fb (d : Nat) : Nat := 2 ^ 20 * (d + 1)

theorem fb_mono {d d' : Nat} (h : d < d') : fb d + 1 < fb d' := by
  unfold fb
  have : 2 ^ 20 * (d + 1) + 2 ^ 20 ≤ 2 ^ 20 * (d' + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- The word and memory variables of a term are below `k`. -/
def _root_.NoCompiler.Rel.Tm.under (k : Nat) : Tm → Bool
  | .var i => decide (i < k)
  | .mvar j => decide (j < k)
  | .rop _ a b => a.under k && b.under k
  | .rwop _ a b => a.under k && b.under k
  | .br _ a b => a.under k && b.under k
  | .uop _ a => a.under k
  | .sh _ a _ => a.under k
  | .shw _ a _ => a.under k
  | .b2w a => a.under k
  | .bnot a => a.under k
  | .ld _ m a => m.under k && a.under k
  | .uf _ a b c => a.under k && b.under k && c.under k
  | .ite c a b => c.under k && a.under k && b.under k
  | .st _ m a v => m.under k && a.under k && v.under k
  | _ => true

/-- Two valuations that agree on the word and memory variables below `k` (and on the rest but
    `w`, `m`) agree on the terms whose variables are below `k`. -/
theorem eval_below {k : Nat} {ρ ρ' : Env} (hw : ∀ i, i < k → ρ.w i = ρ'.w i)
    (hh : ρ.h = ρ'.h) (hm : ∀ j, j < k → ρ.m j = ρ'.m j) (hu : ρ.u = ρ'.u) :
    ∀ t : Tm, t.under k = true → t.eval ρ = t.eval ρ' := by
  intro t ht
  induction t with
  | var i => simp only [Tm.under, decide_eq_true_eq] at ht; simp [Tm.eval, hw i ht]
  | hv => simp [Tm.eval, hh]
  | mvar j => simp only [Tm.under, decide_eq_true_eq] at ht; simp [Tm.eval, hm j ht]
  | lit | blit => rfl
  | uf => simp_all [Tm.under, Tm.eval]
  | _ => simp_all [Tm.under, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

/-- Agreement below `k`. -/
structure Agree (k : Nat) (ρ ρ' : Env) : Prop where
  w : ∀ i, i < k → ρ'.w i = ρ.w i
  h : ρ'.h = ρ.h
  m : ∀ j, j < k → ρ'.m j = ρ.m j
  u : ρ'.u = ρ.u

theorem Agree.refl (k : Nat) (ρ : Env) : Agree k ρ ρ := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩

theorem Agree.trans {k k' : Nat} {ρ ρ' ρ'' : Env} (h1 : Agree k ρ ρ') (h2 : Agree k' ρ' ρ'')
    (hk : k ≤ k') : Agree k ρ ρ'' :=
  ⟨fun i hi => (h2.w i (by omega)).trans (h1.w i hi), h2.h.trans h1.h,
    fun j hj => (h2.m j (by omega)).trans (h1.m j hj), h2.u.trans h1.u⟩

theorem Agree.mono {k k' : Nat} {ρ ρ' : Env} (h : Agree k' ρ ρ') (hk : k ≤ k') : Agree k ρ ρ' :=
  ⟨fun i hi => h.w i (by omega), h.h, fun j hj => h.m j (by omega), h.u⟩

theorem Agree.eval {k : Nat} {ρ ρ' : Env} (h : Agree k ρ ρ') (t : Tm) (ht : t.under k = true) :
    t.eval ρ' = t.eval ρ :=
  eval_below h.w h.h h.m h.u t ht

theorem Agree.W {k : Nat} {ρ ρ' : Env} (h : Agree k ρ ρ') (t : Tm) (ht : t.under k = true) :
    t.W ρ' = t.W ρ := by simp only [Tm.W, h.eval t ht]

theorem Agree.B {k : Nat} {ρ ρ' : Env} (h : Agree k ρ ρ') (t : Tm) (ht : t.under k = true) :
    t.B ρ' = t.B ρ := by simp only [Tm.B, h.eval t ht]

theorem Agree.M {k : Nat} {ρ ρ' : Env} (h : Agree k ρ ρ') (t : Tm) (ht : t.under k = true) :
    t.M ρ' = t.M ρ := by simp only [Tm.M, h.eval t ht]

theorem Agree.holds {k : Nat} {ρ ρ' : Env} (h : Agree k ρ ρ') {P : Path}
    (hb : P.all (fun q => q.1.under k) = true) (hP : P.Holds ρ) : P.Holds ρ' := by
  intro q hq
  rw [h.B q.1 (List.all_eq_true.1 hb q hq)]; exact hP q hq

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (J : SumSpec)

/-- The loop's variables at its head, from the explored state `oA`. -/
def SumSpec.bEnv (oA : Rel.Side) (ρ : Env) : Env :=
  ρ.cutUsing (pin J.C [] oA oA) (J.C.memories oA oA)

/-- Check a binding used to initialize a model of a sum loop. -/
def SumSpec.headWordOk (oA : Rel.Side) (P : Path) (v : Nat) (t : Tm) : Bool :=
  match pin J.C [] oA oA v with
  | some bound => eqUnder dec 1 P bound t
  | none => false

theorem SumSpec.headWordOk_sound {oA : Rel.Side} {P : Path} {v : Nat} {t : Tm}
    (hdec : DecSound dec) (checked : J.headWordOk (dec := dec) oA P v t = true)
    {ρ : Env} (path : P.Holds ρ) : (J.bEnv oA ρ).w v = t.W ρ := by
  unfold SumSpec.headWordOk at checked
  split at checked
  · rename_i pinned binding
    simp only [SumSpec.bEnv, Env.cutUsing, binding, Option.getD_some]
    exact eqUnder_sound hdec 1 _ _ _ checked path
  · cases checked

/-- The fold the loop computes, from the head the explored state `oA` reaches. -/
def SumSpec.rhs (oA : Rel.Side) (ρ : Env) : Word :=
  let ρb := J.bEnv oA ρ
  wfold J.op (ρb.w J.a) (fun i => J.G ρb (ρb.w J.k + BitVec.ofNat 64 i))
    ((J.N.W ρb).toNat - (ρb.w J.k).toNat)

/-- **What a jump's result is**: the `d`-th jump's fresh result variable holds the fold. -/
def SumSpec.Fact (d : Nat) (oA : Rel.Side) (ρ : Env) : Prop := ρ.w (fb d) = J.rhs oA ρ

/-- The exit cut's variables at the continuation: the fixed ones as pinned at the head, the result
    the fresh variable. -/
def SumSpec.θE (d : Nat) (oA : Rel.Side) (v : Nat) : Option Tm :=
  if v = J.s then some (.var (fb d)) else if v ∈ J.fixed then pin J.C [] oA oA v else none

/-- The exit cut's memory at the continuation: the head's. -/
def SumSpec.μE (oA : Rel.Side) (j : Nat) : Option Tm := if j = J.E.mem then some oA.mem else none

/-- The continuation: the exit with the head's terms. -/
def SumSpec.cont (d : Nat) (oA : Rel.Side) : Rel.Side :=
  ⟨some J.E.pcL, fun r => match J.E.regsL.find? (fun q => q.1.val == r) with
    | some q => substUsing (J.θE d oA) (J.μE oA) q.2
    | none => .var (fb d + 1 + r), oA.mem⟩

/-- The continuation's path: the path so far and the exit cut's facts. -/
def SumSpec.contPath (d : Nat) (oA : Rel.Side) (P : Path) : Path :=
  P ++ factsPath (J.E.facts.map (substUsing (J.θE d oA) (J.μE oA)))

/-- What the fold's value needs to stay the same when variables from `fb d` on change. -/
def SumSpec.stable (d : Nat) (oA : Rel.Side) : Bool :=
  J.C.vars.all (fun v => match pin J.C [] oA oA v with
    | some t => t.under (fb d) | none => false) &&
    (J.C.base oA oA).under (fb d) && !J.C.keepMemL && J.C.memRight == none &&
    Tm.within (J.k :: J.fixed) J.C.mem J.g && Tm.within J.fixed J.C.mem J.N &&
    J.C.vars.contains J.k && J.C.vars.contains J.a && J.fixed.all J.C.vars.contains &&
    J.C.vars.all (fun v => match pin J.C [] oA oA v with | some t => isWT t | none => false) &&
    (J.C.base oA oA).isM

/-- The jump at an explored state `oA` (at the loop's head) with path `P`, as the `d`-th jump. -/
def SumSpec.jumpOk (c : Img) (D : DomT) (d : Nat) (oA : Rel.Side) (P : Path) : Bool :=
  J.check I dec c D && J.E.slotsL.isEmpty && J.E.vars.all (fun v => v == J.s || J.fixed.contains v) &&
    J.E.regsL.all (fun q => Tm.within J.E.vars J.E.mem q.2) &&
    J.E.facts.all (Tm.within J.E.vars J.E.mem) &&
    checkCut I dec J.C [] oA oA P &&
    dec P (norm (substUsing (pin J.C [] oA oA) (J.C.memories oA oA) (.br .bltu (.var J.k) J.N))) == some true &&
    P.all (fun q => q.1.under (fb d)) && oA.mem.under (fb d) && oA.mem.isM &&
    J.stable d oA

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {J : SumSpec}

/-- The fold depends only on what is below `fb d`. -/
theorem SumSpec.rhs_congr {d : Nat} {oA : Rel.Side} (hs : J.stable d oA = true) {ρ ρ' : Env}
    (h : Agree (fb d) ρ ρ') : J.rhs oA ρ' = J.rhs oA ρ := by
  unfold SumSpec.stable at hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpins, hbase⟩, hkeep⟩, hmr⟩, hgw⟩, hNw⟩, hkC⟩, haC⟩, hfixC⟩, -⟩, -⟩ := hs
  have hw32 : ∀ i, i < 32 → i ∉ J.C.vars → (J.bEnv oA ρ').w i = (J.bEnv oA ρ).w i := fun i hi hn => by
    simp only [SumSpec.bEnv, Env.cutUsing, pin_none hn]
    exact h.w i (by unfold fb; omega)
  have hvar : ∀ v ∈ J.C.vars, (J.bEnv oA ρ').w v = (J.bEnv oA ρ).w v := fun v hv => by
    have := hpins v hv
    simp only [SumSpec.bEnv, Env.cutUsing]
    split
    · rename_i t ht; rw [ht] at this; exact h.W t this
    · rename_i ht; rw [ht] at this; cases this
  have hmem : (J.bEnv oA ρ').m J.C.mem = (J.bEnv oA ρ).m J.C.mem := by
    simp only [SumSpec.bEnv, Env.cutUsing, Cut.memories, hmr, hkeep]
    simp only [ite_false, beq_self_eq_true, ite_true, Bool.false_eq_true]
    exact h.M _ hbase
  have hu : (J.bEnv oA ρ').u = (J.bEnv oA ρ).u := by simp [SumSpec.bEnv, Env.cutUsing, h.u]
  -- the vars < 32 are not cut variables (`J.check` makes the cut well formed; here: from `fb`)
  have hall : ∀ i, (i < 32 ∨ i ∈ J.fixed) → (J.bEnv oA ρ').w i = (J.bEnv oA ρ).w i := by
    intro i hi
    by_cases hc : i ∈ J.C.vars
    · exact hvar i hc
    · rcases hi with hi | hi
      · exact hw32 i hi hc
      · exact absurd (hfixC i hi) hc
  have hN : J.N.W (J.bEnv oA ρ') = J.N.W (J.bEnv oA ρ) := Tm.W_within hall hmem hu _ hNw
  have hk : (J.bEnv oA ρ').w J.k = (J.bEnv oA ρ).w J.k := hvar _ hkC
  have ha : (J.bEnv oA ρ').w J.a = (J.bEnv oA ρ).w J.a := hvar _ haC
  have hG : ∀ c, J.G (J.bEnv oA ρ') c = J.G (J.bEnv oA ρ) c := fun c => by
    unfold SumSpec.G
    apply Tm.W_within (vs := J.k :: J.fixed) (mv := J.C.mem)
      (ρ := { J.bEnv oA ρ' with w := fun i => if i = J.k then c else (J.bEnv oA ρ').w i })
      (ρ' := { J.bEnv oA ρ with w := fun i => if i = J.k then c else (J.bEnv oA ρ).w i }) _ hmem hu _ hgw
    intro i hi
    by_cases hik : i = J.k
    · simp [hik]
    · simp only [hik, ite_false]
      rcases hi with hi | hi
      · exact hall i (Or.inl hi)
      · exact hall i (Or.inr (by simpa [hik] using hi))
  unfold SumSpec.rhs
  simp only [hN, hk, ha, hG]

theorem SumSpec.fact_congr {d : Nat} {oA : Rel.Side} (hs : J.stable d oA = true) {ρ ρ' : Env}
    (h : Agree (fb d + 1) ρ ρ') (hf : J.Fact d oA ρ) : J.Fact d oA ρ' := by
  unfold SumSpec.Fact at *
  rw [h.w _ (by omega), J.rhs_congr hs (h.mono (by omega)), hf]

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {J : SumSpec}

/-- The valuation after a jump: the result and the exit state's registers as the fresh variables. -/
def jumpEnv (M : Mach Img DomT) (d : Nat) (ρ : Env) (x : Word) (uE : M.S) : Env :=
  { ρ with w := fun i => if i = fb d then x else if fb d < i then Gen.regN (M := M) uE (i - fb d - 1)
    else ρ.w i }

theorem jumpEnv_res (M : Mach Img DomT) (d : Nat) (ρ : Env) (x : Word) (uE : M.S) :
    (jumpEnv M d ρ x uE).w (fb d) = x := by
  simp [jumpEnv]

private theorem jump_sound_with (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT} {d : Nat}
    {oA : Rel.Side} {P : Path} (hj : J.jumpOk I dec c D d oA P = true) (hpc : oA.pc = some J.h)
    (w0 : Nat → Word) {ρ : Env} (hw : ∀ i, i < 32 → ρ.w i = w0 i) (hu : ρ.u = M.uf)
    (hret : M.retOk (ρ.w I.ra)) {uJ : M.S} (hrep : Rep M I.ra ρ oA uJ) (hP : P.Holds ρ)
    {n : Nat} {sf : M.S} (hrun : Core.Run.N (M.step c) (M.inD D) n uJ sf)
    (result : Word)
    (finish : let ρb := J.bEnv oA ρ
      J.check I dec c D = true → ρb.u = M.uf → (∀ i, i < 32 → ρb.w i = w0 i) →
      ρb.w J.k < J.N.W ρb → J.Inv M I w0 ρb (ρb.w J.k) (ρb.w J.a) uJ →
      ∃ uE m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m uE sf ∧
        Core.Steps (M.step c) (M.inD D) uJ uE ∧ J.Exit M I w0 ρb result uE) :
    ∃ uE m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m uE sf ∧
      Core.Steps (M.step c) (M.inD D) uJ uE ∧ ∃ ρ' : Env, Agree (fb d) ρ ρ' ∧
        Rep M I.ra ρ' (J.cont d oA) uE ∧ (J.contPath d oA P).Holds ρ' ∧ ρ'.w (fb d) = result := by
  unfold SumSpec.jumpOk at hj
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff, Bool.or_eq_true,
    List.contains_iff_mem] at hj
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hck, hEsl⟩, hEvars⟩, hEregs⟩, hEfacts⟩, hcut⟩, hlt⟩, hPb⟩, hmb⟩, hmM⟩, hst⟩ := hj
  have hck' := hck
  unfold SumSpec.check at hck'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true, List.contains_iff_mem] at hck'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hretL⟩, hpcR⟩, -⟩, hslL⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, hEwf⟩, hEret⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hfixC⟩, hsEv⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hck'
  have hvars32 : ∀ (C : Cut), C.wf = true → ∀ i, i < 32 → i ∉ C.vars := fun C hwf i hi hm => by
    simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    have := hwf.1.1.1.1.1.1.1 i hm; omega
  -- the loop's head cut holds at the explored state
  have hpcLo : J.C.pcLo = some J.h := by simp [Cut.pcLo, hretL, SumSpec.h]
  have hpL : oA.pc = J.C.pcLo := by rw [hpc, hpcLo]
  have hpR : oA.pc = some J.C.pcR := by rw [hpc, hpcR]; rfl
  have hch := checkCut_sound hI hdec hcut hrep hrep hpL hpR hP
  have hcut' := hcut
  unfold checkCut at hcut'
  simp only [Bool.and_eq_true] at hcut'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hvarsC⟩, hM⟩, hMR⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcut'
  have hθ := pin_isW hvarsC
  have hμ := cutMemories_isM hM hMR
  let ρb := J.bEnv oA ρ
  have hbw : ∀ i, i < 32 → ρb.w i = w0 i := fun i hi => by
    simp only [ρb, SumSpec.bEnv, Env.cutUsing, pin_none (hvars32 _ hwf i hi)]; exact hw i hi
  have hbu : ρb.u = M.uf := by simp [ρb, SumSpec.bEnv, Env.cutUsing, hu]
  have hbra : ρb.w I.ra = ρ.w I.ra := by
    simp only [ρb, SumSpec.bEnv, Env.cutUsing, pin_none (hvars32 _ hwf _ hI.ra_lt)]
  have hinv : J.Inv M I w0 ρb (ρb.w J.k) (ρb.w J.a) uJ :=
    ⟨ρb, by rw [hbra]; exact hch, by rw [hbra]; exact hret, hbu, hbw, rfl, rfl, fun _ _ => rfl, rfl⟩
  have hkN : ρb.w J.k < J.N.W ρb := by
    have e1 := hdec ρ P _ true hlt hP
    rw [norm_B, Tm.B, substUsing_eval' ρ hθ hμ, ← Tm.B,
      show Tm.br .bltu (.var J.k) J.N = NLemma.ltT (.var J.k) J.N from rfl, NLemma.ltT_B] at e1
    rw [BitVec.lt_def]; exact of_decide_eq_true e1
  obtain ⟨uE, m, hm, hrunE, hstE, hex⟩ := finish hck hbu hbw hkN hinv
  obtain ⟨ρE, hcE, -, huE, hwE, hsE, hfixE, hmemE⟩ := hex
  obtain ⟨hEpc, -, hElive, -, hExi, -, hEregL, -, hEmemL, -, hEfactsH⟩ := hcE
  obtain ⟨-, -, -, -, -, -, -, -, hCmem, -, -⟩ := hch
  refine ⟨uE, m, hm, hrunE, hstE, ?_⟩
  let ρ' := jumpEnv M d ρ result uE
  have hag : Agree (fb d) ρ ρ' :=
    ⟨fun i hi => by simp [ρ', jumpEnv, show i ≠ fb d by omega, show ¬ fb d < i by omega],
      rfl, fun _ _ => rfl, rfl⟩
  -- the memory at the exit is the head's
  have hmemJ : M.mem uJ = ρb.m J.C.mem := by
    rw [hCmem]; simp only [Cut.memL, cutMem, hslL, List.foldr_nil]; rfl
  have hmE : ρE.m J.E.mem = oA.mem.M ρ' := by
    rw [hag.M _ hmb, ← hrep.2.2.2.2.1, hmemJ, ← hmemE, hEmemL]
    simp only [Cut.memL, cutMem, hEsl, List.foldr_nil]; rfl
  -- the exit cut's variables
  have hθE : ∀ i t, J.θE d oA i = some t → isWT t = true := fun i t h => by
    unfold SumSpec.θE at h
    split at h
    · cases h; rfl
    · split at h
      · exact hθ _ _ h
      · cases h
  have hμE : ∀ j t, J.μE oA j = some t → t.isM = true := fun j t h => by
    unfold SumSpec.μE at h; split at h
    · cases h; exact hmM
    · cases h
  have hagE : ∀ i, (i < 32 ∨ i ∈ J.E.vars) → ρE.w i = (ρ'.cutUsing (J.θE d oA) (J.μE oA)).w i := by
    intro i hi
    rcases hi with hi | hi
    · have hs : i ≠ J.s := fun h => hvars32 _ hEwf i hi (h ▸ hsEv)
      have hf : i ∉ J.fixed := fun h => hvars32 _ hwf i hi (hfixC i h)
      simp only [Env.cutUsing, SumSpec.θE, hs, hf, ite_false]
      rw [hwE i hi, hag.w i (by unfold fb; omega), hw i hi]
    · by_cases hs : i = J.s
      · subst hs
        have e : (ρ'.cutUsing (J.θE d oA) (J.μE oA)).w J.s = result := by
          simp only [Env.cutUsing, SumSpec.θE, ite_true]
          exact jumpEnv_res M d ρ _ uE
        rw [e]; exact hsE
      · have hf : i ∈ J.fixed := by rcases hEvars i hi with h | h; exact absurd h hs; exact h
        have hiC := hfixC i hf
        have hpv := hvarsC
        rw [List.all_eq_true] at hpv
        have hpi := hpv i hiC
        simp only [Env.cutUsing, SumSpec.θE, hs, hf, ite_false, ite_true]
        split
        · rename_i t ht
          rw [hfixE i hf hi]
          have hsb := hst
          unfold SumSpec.stable at hsb
          simp only [Bool.and_eq_true, List.all_eq_true] at hsb
          have hb := hsb.1.1.1.1.1.1.1.1.1.1 i hiC
          rw [ht] at hb
          rw [hag.W t hb]
          simp only [ρb, SumSpec.bEnv, Env.cutUsing, ht]
        · rename_i ht; rw [ht] at hpi; cases hpi
  have hmE' : ρE.m J.E.mem = (ρ'.cutUsing (J.θE d oA) (J.μE oA)).m J.E.mem := by
    simp only [Env.cutUsing, SumSpec.μE, ite_true]; exact hmE
  have huE' : ρE.u = (ρ'.cutUsing (J.θE d oA) (J.μE oA)).u := by
    simp [Env.cutUsing, ρ', jumpEnv, huE, hu]
  have hsubW : ∀ t, Tm.within J.E.vars J.E.mem t = true →
      (substUsing (J.θE d oA) (J.μE oA) t).eval ρ' = t.eval ρE := fun t ht => by
    rw [substUsing_eval' ρ' hθE hμE]
    exact (Tm.eval_within hagE hmE' huE' t ht).symm
  refine ⟨ρ', hag, ⟨?_, hElive, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show M.pc uE = J.E.pcL
    simpa [Cut.pcLo, hEret] using hEpc
  · intro r hr
    simp only [Gen.get, SumSpec.cont]
    split
    · rename_i q hq
      have hmq := List.mem_of_find?_eq_some hq
      have he := List.find?_some hq
      simp only [beq_iff_eq] at he
      rw [← he, hEregL q hmq, Tm.W, Tm.W, hsubW q.2 (hEregs q hmq)]
    · simp [Tm.W, Tm.eval, ρ', jumpEnv, Gen.regN, hr, show fb d + 1 + r ≠ fb d by omega,
        show fb d < fb d + 1 + r by omega, show fb d + 1 + r - fb d - 1 = r by omega]
  · intro k _ hb
    simp only [Gen.get, SumSpec.cont] at hb
    split at hb
    · rename_i q hq
      have he := List.find?_some hq
      simp only [beq_iff_eq] at he
      have := q.1.isLt; omega
    · simp [Tm.isB] at hb
  · show M.mem uE = oA.mem.M ρ'
    rw [hag.M _ hmb, hmemE, ← hmemJ, hrep.2.2.2.2.1]
  · apply M.xrep_init _ _ _ hExi
    intro r hr
    have hn : J.E.regsL.find? (fun q => q.1.val == r) = none := by
      rw [List.find?_eq_none]; intro q _; have := q.1.isLt; simp only [beq_iff_eq]; omega
    have hc : (J.cont d oA).regs r = .var (fb d + 1 + r) := by simp only [SumSpec.cont, hn]
    rw [hc]
    refine ⟨(fun w h => by cases h), ?_⟩
    simp [Tm.W, Tm.eval, ρ', jumpEnv, Gen.regN, show fb d + 1 + r ≠ fb d by omega,
      show fb d < fb d + 1 + r by omega, show fb d + 1 + r - fb d - 1 = r by omega,
      show ¬ r < 32 by omega, show 64 ≤ r from hr]
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hag.holds (List.all_eq_true.2 hPb) hP q hq
    · refine factsPath_holds (fun f hf => ?_) q hq
      obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
      rw [Tm.B, hsubW f0 (hEfacts f0 hf0), ← Tm.B]
      exact hEfactsH f0 hf0
  · exact jumpEnv_res M d ρ _ uE

/-- **A jump, sound.** From the explored state at the loop's head (whose path holds), the run
    reaches the loop's exit; a valuation that agrees with the head's below `fb d` represents the
    continuation there, its path holds, and the result is the fold. -/
theorem jump_sound (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT} {d : Nat}
    {oA : Rel.Side} {P : Path} (hj : J.jumpOk I dec c D d oA P = true) (hpc : oA.pc = some J.h)
    (w0 : Nat → Word) {ρ : Env} (hw : ∀ i, i < 32 → ρ.w i = w0 i) (hu : ρ.u = M.uf)
    (hret : M.retOk (ρ.w I.ra)) {uJ : M.S} (hrep : Rep M I.ra ρ oA uJ) (hP : P.Holds ρ)
    {n : Nat} {sf : M.S} (hrun : Core.Run.N (M.step c) (M.inD D) n uJ sf) :
    ∃ uE m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m uE sf ∧
      Core.Steps (M.step c) (M.inD D) uJ uE ∧ ∃ ρ' : Env, Agree (fb d) ρ ρ' ∧
        Rep M I.ra ρ' (J.cont d oA) uE ∧ (J.contPath d oA P).Holds ρ' ∧ J.Fact d oA ρ' := by
  obtain ⟨uE, m, hm, rest, steps, ρ', agree, rep, path, value⟩ :=
    jump_sound_with hI hdec hj hpc w0 hw hu hret hrep hP hrun (J.rhs oA ρ)
      (fun hck hbu hbw hkN hinv =>
        sum_sound hI hdec hck w0 _ hbu hbw _ _ _ _ n sf rfl hkN hinv hrun)
  have stable : J.stable d oA = true := by
    simp only [SumSpec.jumpOk, Bool.and_eq_true] at hj
    exact hj.2
  exact ⟨uE, m, hm, rest, steps, ρ', agree, rep, path, value.trans (J.rhs_congr stable agree).symm⟩

/-- Interpret the result of a checked sum jump using a model preserved at each visit. -/
theorem jump_model_sound (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT} {d : Nat}
    {oA : Rel.Side} {P : Path} (hj : J.jumpOk I dec c D d oA P = true) (hpc : oA.pc = some J.h)
    (w0 : Nat → Word) {ρ : Env} (hw : ∀ i, i < 32 → ρ.w i = w0 i) (hu : ρ.u = M.uf)
    (hret : M.retOk (ρ.w I.ra)) {uJ : M.S} (hrep : Rep M I.ra ρ oA uJ) (hP : P.Holds ρ)
    {n : Nat} {sf : M.S} (hrun : Core.Run.N (M.step c) (M.inD D) n uJ sf)
    (acc : Nat → Word)
    (initial : acc ((J.bEnv oA ρ).w J.k).toNat = (J.bEnv oA ρ).w J.a)
    (update : ∀ k : Word, k < J.N.W (J.bEnv oA ρ) →
      J.op (acc k.toNat) (J.G (J.bEnv oA ρ) k) = acc (k.toNat + 1)) :
    ∃ uE m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m uE sf ∧
      Core.Steps (M.step c) (M.inD D) uJ uE ∧ ∃ ρ' : Env, Agree (fb d) ρ ρ' ∧
        Rep M I.ra ρ' (J.cont d oA) uE ∧ (J.contPath d oA P).Holds ρ' ∧ ρ'.w (fb d) = acc (J.N.W (J.bEnv oA ρ)).toNat := by
  apply jump_sound_with hI hdec hj hpc w0 hw hu hret hrep hP hrun
  intro ρb hck hbu hbw hkN hinv
  change acc (ρb.w J.k).toNat = ρb.w J.a at initial
  rw [← initial] at hinv
  exact sum_model_sound hI hdec hck w0 _ hbu hbw acc update n _ _ _ hkN hinv hrun

end

end NoCompiler.Rel.Reorder
