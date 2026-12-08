import NoCompiler.Rel.Reorder.Rule
import NoCompiler.Rel.Reorder.Unit

/-!
One side of the reorder rule from a checker run (any ISA of the generic checker).

The unit head `h` carries a cut `C` (both of its sides the same: one machine state). The rank,
`N` and the cells are small expressions over the head state's registers (`AExp`), so a visit's
cells are a function of the state. One exploration from the head (cuts at `h` and at the nest's
exit `e`, one visit each) must end, on every path:

* with `unitWrites` (stores in the zone or at the visit's cells);
* back at `h` with the cut re-established, `rank' = rank + 1 < N`, `N' = N`; or
* at `e` with `rank + 1 = N`.

Then `seg_step` and `writes` of `Side.Ok` hold (`spec_seg`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen

/-- Expressions for ranks, bounds and cell addresses: over the head state's registers and its
    8-byte memory words at a register plus an offset (`slot`), and, for ranks and bounds only, the
    head cut's variables (`cvar`). -/
inductive AExp where
  | lit (w : Word)
  | reg (r : Nat)
  | slot (r : Nat) (k : Word)
  | cvar (v : Nat)
  | add (a b : AExp)
  | mul (a b : AExp)
  /-- A 32-bit operation, sign-extended (`addw`, `mulw`, …: a compiler's `int` arithmetic). -/
  | rw (op : RWOp) (a b : AExp)
  deriving DecidableEq, Repr

namespace AExp
/-- The value at a state with registers `g` and memory `m`; `cv` the cut variables. -/
def eval (g : Nat → Word) (m : Word → Byte) (cv : Nat → Word) : AExp → Word
  | lit w => w
  | reg r => g r
  | slot r k => loadVal .ld m (g r + k)
  | cvar v => cv v
  | add a b => a.eval g m cv + b.eval g m cv
  | mul a b => a.eval g m cv * b.eval g m cv
  | rw op a b => evalRW op (a.eval g m cv) (b.eval g m cv)

/-- As a term of a symbolic side; `cvT` the cut variables' terms. -/
def toTm (σ : Rel.Side) (cvT : Nat → Tm) : AExp → Tm
  | lit w => .lit w
  | reg r => Gen.get σ r
  | slot r k => .ld .ld σ.mem (.rop .add (Gen.get σ r) (.lit k))
  | cvar v => cvT v
  | add a b => .rop .add (a.toTm σ cvT) (b.toTm σ cvT)
  | mul a b => .rop .mul (a.toTm σ cvT) (b.toTm σ cvT)
  | rw op a b => .rwop op (a.toTm σ cvT) (b.toTm σ cvT)

/-- Registers below 32; cut variables only if `cv`. -/
def regsOk (cv : Bool) : AExp → Bool
  | lit _ => true
  | reg r | slot r _ => decide (r < 32)
  | cvar _ => cv
  | add a b | mul a b | rw _ a b => a.regsOk cv && b.regsOk cv

theorem toTm_W (ρ : Env) (σ : Rel.Side) (cvT : Nat → Tm) : ∀ e : AExp,
    (e.toTm σ cvT).W ρ = e.eval (fun r => (Gen.get σ r).W ρ) (σ.mem.M ρ) (fun v => (cvT v).W ρ)
  | lit _ => rfl
  | reg _ => rfl
  | slot _ _ => rfl
  | cvar _ => rfl
  | add a b => by
    show evalR .add ((a.toTm σ cvT).W ρ) ((b.toTm σ cvT).W ρ) = _
    rw [toTm_W ρ σ cvT a, toTm_W ρ σ cvT b]; simp [evalR, eval]
  | mul a b => by
    show evalR .mul ((a.toTm σ cvT).W ρ) ((b.toTm σ cvT).W ρ) = _
    rw [toTm_W ρ σ cvT a, toTm_W ρ σ cvT b]; simp [evalR, eval]
  | rw op a b => by
    show evalRW op ((a.toTm σ cvT).W ρ) ((b.toTm σ cvT).W ρ) = _
    rw [toTm_W ρ σ cvT a, toTm_W ρ σ cvT b]; rfl

theorem eval_congr {g g' : Nat → Word} {m : Word → Byte} {cv cv' : Nat → Word} {b : Bool} :
    ∀ e : AExp, e.regsOk b = true → (∀ r, r < 32 → g r = g' r) → (b = true → cv = cv') →
    e.eval g m cv = e.eval g' m cv'
  | lit _, _, _, _ => rfl
  | reg r, h, hg, _ => by simp [regsOk] at h; exact hg r h
  | slot r k, h, hg, _ => by simp [regsOk] at h; simp only [eval, hg r h]
  | cvar v, h, _, hc => by simp only [regsOk] at h; simp only [eval, hc h]
  | add a b, h, hg, hc => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg hc, eval_congr b h.2 hg hc]
  | mul a b, h, hg, hc => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg hc, eval_congr b h.2 hg hc]
  | rw _ a b, h, hg, hc => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg hc, eval_congr b h.2 hg hc]
end AExp

/-- What the certificate gives for one side. -/
structure Spec where
  C : Cut
  exit : Word
  rank : AExp
  N : AExp
  cells : List AExp
  zone : Nat
  fuel : Nat

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (S : Spec)

def Spec.h : Word := S.C.pcL

def Spec.start : Rel.Side := cutSide false (some S.h) S.C.regsL S.C.slotsL S.C.mem

/-- A start-side term: at the head visit, simplified under the cut's facts (a slot the cut
    declares resolves to its value). -/
def Spec.sT (e : AExp) : Tm := simpP dec (factsPath S.C.facts) (e.toTm S.start .var)

/-- The cut variables' terms at an explored end (their values at the next visit). -/
def Spec.cvE (o : Rel.Side) (v : Nat) : Tm := (pin S.C [] o o v).getD (.var v)

/-- An end-side term. -/
def Spec.eT (o : Rel.Side) (e : AExp) : Tm := e.toTm o (S.cvE o)

def Spec.cfg (c : Img) (D : DomT) : Cfg Img DomT :=
  ⟨c, D, I.inDom, [(S.h, 1), (S.exit, 1)], dec, resolveP dec⟩

/-- One path end of the unit's exploration. -/
def Spec.endOk (o : Rel.Side × Path) : Bool :=
  let σh := S.start
  unitWrites I dec S.zone (S.cells.map (S.sT dec)) (Rel.base σh.mem) [o] &&
    match o.1.pc with
    | some p =>
      if p == S.h then
        checkCut I dec S.C [] o.1 o.1 o.2 &&
          dec o.2 (eqT (S.eT o.1 S.rank) (.rop .add (S.sT dec S.rank) (.lit 1))) == some true &&
          dec o.2 (.br .bltu (S.eT o.1 S.rank) (S.sT dec S.N)) == some true &&
          dec o.2 (eqT (S.eT o.1 S.N) (S.sT dec S.N)) == some true
      else if p == S.exit then
        dec o.2 (eqT (.rop .add (S.sT dec S.rank) (.lit 1)) (S.sT dec S.N)) == some true
      else false
    | none => false

/-- The explored ends of one unit (empty if the exploration fails; `check` rejects that). -/
def Spec.ends (c : Img) (D : DomT) : List (Rel.Side × Path) :=
  (explore I (S.cfg I dec c D) S.fuel [] S.start (factsPath S.C.facts)).getD []

/-- The side's check. -/
def Spec.check (c : Img) (D : DomT) : Bool :=
  S.C.wf && !S.C.retL && S.C.pcR == S.C.pcL && S.C.regsR == S.C.regsL &&
    S.C.slotsR == S.C.slotsL && S.C.memRight == none && !S.C.baseC && !S.C.baseR &&
    S.rank.regsOk true && S.N.regsOk true && S.cells.all (AExp.regsOk false) && S.exit != S.h &&
    (stores S.start.mem).all (fun p => Gen.inZone I S.zone p.1 p.2) &&
    match explore I (S.cfg I dec c D) S.fuel [] S.start (factsPath S.C.facts) with
    | some outs => outs.all (S.endOk I dec)
    | none => false

end

section
variable {Img DomT : Type} (M : Mach Img DomT)

/-- The head invariant: the cut holds (one state on both of its sides) with rank `k` and bound
    `N`; the entry registers `w0`. -/
def Spec.Inv (I : Isa Img DomT) (S : Spec) (w0 : Nat → Word) (N : Nat) (k : Nat)
    (u : M.S) : Prop :=
  ∃ ρ : Env, CutHolds (M := M) I.ra S.C ρ (ρ.w I.ra) u u ∧ M.retOk (ρ.w I.ra) ∧ ρ.u = M.uf ∧
    (∀ i, i < 32 → ρ.w i = w0 i) ∧ (S.rank.eval (M.reg u) (M.mem u) ρ.w).toNat = k ∧
    (S.N.eval (M.reg u) (M.mem u) ρ.w).toNat = N

def Spec.Exit (S : Spec) (u : M.S) : Prop := M.pc u = S.exit ∧ M.live u

def Spec.addrs (S : Spec) (u : M.S) : List Word := S.cells.map (·.eval (M.reg u) (M.mem u) fun _ => 0)

def Spec.Z (I : Isa Img DomT) (S : Spec) (w0 : Nat → Word) (x : Word) : Prop :=
  (zoneRegion (w0 I.sp) S.zone).mem x

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {S : Spec}

theorem regs_of_rep {ρ : Env} {σ : Rel.Side} {u : M.S} (h : Rep M I.ra ρ σ u) (cvT : Nat → Tm)
    (e : AExp) {b : Bool} (he : e.regsOk b = true) :
    (e.toTm σ cvT).W ρ = e.eval (M.reg u) (M.mem u) (fun v => (cvT v).W ρ) := by
  rw [AExp.toTm_W, ← h.2.2.2.2.1]
  exact AExp.eval_congr e he (fun r hr => h.get hr) fun _ => rfl

/-- A cell's value does not depend on the cut variables. -/
theorem cell_cv {g : Nat → Word} {m : Word → Byte} {cv cv' : Nat → Word} (e : AExp)
    (he : e.regsOk false = true) : e.eval g m cv = e.eval g m cv' :=
  AExp.eval_congr e he (fun _ _ => rfl) (fun h => by cases h)

theorem sT_W (hdec : DecSound dec) {ρ : Env} (hP : (factsPath S.C.facts).Holds ρ) (e : AExp) :
    (S.sT dec e).W ρ = (e.toTm S.start .var).W ρ :=
  simpP_W hdec hP _

/-- The cut variables after re-establishing the cut at an end are the end-side terms' values. -/
theorem cutUsing_w (ρ : Env) (o : Rel.Side) (μ : Nat → Option Tm) (v : Nat) :
    (ρ.cutUsing (pin S.C [] o o) μ).w v = (S.cvE o v).W ρ := by
  simp only [Env.cutUsing, Spec.cvE]
  split <;> rename_i h <;> simp [h] <;> rfl

/-- **One side from its check**: the segment steps and the writes of `Side.Ok`. -/
theorem spec_seg (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (hck : S.check I dec c D = true) (w0 : Nat → Word) (N : Nat) :
    ∀ k u n sf, S.Inv M I w0 N k u → k < N → Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        (∀ x, x ∉ S.addrs M u → ¬ S.Z I w0 x → M.mem u' x = M.mem u x) ∧
        (∃ ρ : Env, (∀ i, i < 32 → ρ.w i = w0 i) ∧ ρ.u = M.uf ∧
          Rep M I.ra (startEnv (M := M) ρ u u) S.start u ∧
          (factsPath S.C.facts).Holds (startEnv (M := M) ρ u u) ∧
          ∃ o ∈ S.ends I dec c D, o.2.Holds (startEnv (M := M) ρ u u) ∧
            Rep M I.ra (startEnv (M := M) ρ u u) o.1 u') ∧
        (k + 1 < N → S.Inv M I w0 N (k + 1) u') ∧ (k + 1 = N → S.Exit M u') := by
  intro k u n sf hinv hkN hrun
  unfold Spec.check at hck
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hretL⟩, hpcR⟩, hregsR⟩, hslotsR⟩, hmemR⟩, hbC⟩, hbR⟩, hrk⟩, hNk⟩,
    hcells⟩, hexh⟩, hzst⟩, hex⟩ := hck
  split at hex
  case h_2 => cases hex
  rename_i outs hexp
  obtain ⟨ρ, hc, hret, huf, hw, hk, hN⟩ := hinv
  have hpcLo : S.C.pcLo = some S.h := by simp [Cut.pcLo, hretL, Spec.h]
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
  obtain ⟨o, ho, hpo, u2, m, hr2, hrun2, hm, hsteps⟩ :=
    explore_sound hI (S.cfg I dec c D) rfl hdec (resolveP_ld hdec) (ρ := ρs) hret huf S.fuel [] _ _ outs
      hexp u n hrep hfacts (by simp [Spec.start, cutSide]) hrun
  have hend := List.all_eq_true.1 hex o ho
  unfold Spec.endOk at hend
  simp only [Bool.and_eq_true] at hend
  obtain ⟨hwr, hcase⟩ := hend
  have hends : S.ends I dec c D = outs := by simp [Spec.ends, hexp]
  refine ⟨u2, m, hm, hrun2, hsteps, ?_, ⟨ρ, hw, huf, hrep, hfacts, o, hends ▸ ho, hpo, hr2⟩, ?_⟩
  · -- writes
    intro x hx hz
    have hsp : ρs.w I.sp = w0 I.sp := hw I.sp hI.sp_lt
    rw [hr2.2.2.2.2.1, hrep.2.2.2.2.1]
    rw [unitWrites_sound I hdec hwr (List.mem_singleton_self o) hpo x (by rw [hsp]; exact hz)
      (fun ct hct e => ?_)]
    · refine (M_of_not_stores ρs x _ fun p hp => Nat.le_of_not_lt fun hlt => hz ?_).symm
      show (zoneRegion (w0 I.sp) S.zone).mem x
      rw [← hsp]; exact Gen.inZone_sound I ρs (hzst p hp) hlt
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hct
      apply hx
      rw [sT_W hdec hfacts, regs_of_rep hrep _ a (hcells a ha), cell_cv a (hcells a ha)] at e
      exact List.mem_map.2 ⟨a, ha, e⟩
  -- the rank, N and the cut at the end
  have dB : ∀ t, dec o.2 t = some true → t.B ρs = true := fun t h => hdec ρs o.2 t true h hpo
  have evS : ∀ e : AExp, e.regsOk true = true → (S.sT dec e).W ρs = e.eval (M.reg u) (M.mem u) ρ.w :=
    fun e he => by rw [sT_W hdec hfacts, regs_of_rep hrep _ e he]; rfl
  have evE : ∀ e : AExp, e.regsOk true = true →
      (S.eT o.1 e).W ρs = e.eval (M.reg u2) (M.mem u2) (fun v => (S.cvE o.1 v).W ρs) :=
    fun e he => regs_of_rep hr2 _ e he
  have hN64 : N < 2 ^ 64 := hN ▸ (S.N.eval (M.reg u) (M.mem u) ρ.w).isLt
  have succNat : ∀ a : Word, a.toNat = k → (a + 1).toNat = k + 1 := fun a ha => by
    rw [BitVec.toNat_add, ha]; simp; omega
  have plusOne : dec o.2 (eqT (.rop .add (S.sT dec S.rank) (.lit 1)) (S.sT dec S.N)) = some true →
      k + 1 = N := fun h => by
    have := dB _ h
    rw [eqT_B, beq_iff_eq] at this
    change evalR .add ((S.sT dec S.rank).W ρs) 1 = _ at this
    rw [evS _ hrk, evS _ hNk] at this
    simp only [evalR] at this
    rw [← hN, ← this, succNat _ hk]
  split at hcase
  · rename_i p hp
    split at hcase
    · rename_i hph
      simp only [beq_iff_eq] at hph
      subst hph
      simp only [Bool.and_eq_true, beq_iff_eq] at hcase
      obtain ⟨⟨⟨hcut, hr1⟩, hlt1⟩, hNe⟩ := hcase
      -- rank' = k + 1 < N, N' = N
      let ρ' := ρs.cutUsing (pin S.C [] o.1 o.1) (S.C.memories o.1 o.1)
      have hw' : ρ'.w = fun v => (S.cvE o.1 v).W ρs := funext fun v => cutUsing_w ρs o.1 _ v
      have hrank : (S.rank.eval (M.reg u2) (M.mem u2) ρ'.w).toNat = k + 1 := by
        have := dB _ hr1
        rw [eqT_B, beq_iff_eq, evE _ hrk] at this
        change _ = evalR .add ((S.sT dec S.rank).W ρs) 1 at this
        rw [evS _ hrk] at this; simp only [evalR] at this
        rw [hw', this, succNat _ hk]
      have hlt : k + 1 < N := by
        have := dB _ hlt1
        rw [show Tm.br .bltu (S.eT o.1 S.rank) (S.sT dec S.N) =
          NLemma.ltT (S.eT o.1 S.rank) (S.sT dec S.N) from rfl, NLemma.ltT_B, evE _ hrk, evS _ hNk,
          ← hw', hrank, hN] at this
        simpa using this
      have hNn : (S.N.eval (M.reg u2) (M.mem u2) ρ'.w).toNat = N := by
        have := dB _ hNe
        rw [eqT_B, beq_iff_eq, evE _ hNk, evS _ hNk] at this
        rw [hw', this, hN]
      refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
      have hvars : ∀ i, i < 32 → i ∉ S.C.vars := fun i hi hm => by
        simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
        have := hwf.1.1.1.1.1.1.1 i hm; omega
      have hpL : o.1.pc = S.C.pcLo := by rw [hp, hpcLo]
      have hpR : o.1.pc = some S.C.pcR := by rw [hp, hpcR]; rfl
      have hch := checkCut_sound hI hdec hcut hr2 hr2 hpL hpR hpo
      have ew : ∀ i, i < 32 →
          (ρs.cutUsing (pin S.C [] o.1 o.1) (S.C.memories o.1 o.1)).w i = ρ.w i := fun i hi => by
        simp [Env.cutUsing, pin_none (hvars i hi), ρs, startEnv]
      have era := ew I.ra hI.ra_lt
      refine ⟨ρ', ?_, ?_, ?_, ?_, hrank, hNn⟩
      · rw [era]; have : ρs.w I.ra = ρ.w I.ra := rfl; rw [← this]; exact hch
      · rw [era]; exact hret
      · show ρs.u = _; simp [ρs, startEnv, huf]
      · intro i hi; rw [ew i hi]; exact hw i hi
    · split at hcase
      · rename_i hpe
        simp only [beq_iff_eq] at hpe
        subst hpe
        simp only [beq_iff_eq] at hcase
        have hkN' := plusOne hcase
        refine ⟨fun h => absurd hkN' (by omega), fun _ => ⟨?_, hr2.2.1⟩⟩
        have := hr2.1; rw [hp] at this; exact this
      · cases hcase
  · cases hcase

end

end NoCompiler.Rel.Reorder
