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

/-- Register expressions for ranks, bounds and cell addresses. -/
inductive AExp where
  | lit (w : Word)
  | reg (r : Nat)
  | add (a b : AExp)
  | mul (a b : AExp)
  deriving DecidableEq, Repr

namespace AExp
def eval (g : Nat → Word) : AExp → Word
  | lit w => w
  | reg r => g r
  | add a b => a.eval g + b.eval g
  | mul a b => a.eval g * b.eval g

def toTm (σ : Rel.Side) : AExp → Tm
  | lit w => .lit w
  | reg r => Gen.get σ r
  | add a b => .rop .add (a.toTm σ) (b.toTm σ)
  | mul a b => .rop .mul (a.toTm σ) (b.toTm σ)

def regsOk : AExp → Bool
  | lit _ => true
  | reg r => decide (r < 32)
  | add a b | mul a b => a.regsOk && b.regsOk

theorem toTm_W (ρ : Env) (σ : Rel.Side) : ∀ e : AExp, (e.toTm σ).W ρ = e.eval (fun r => (Gen.get σ r).W ρ)
  | lit _ => rfl
  | reg _ => rfl
  | add a b => by
    show evalR .add ((a.toTm σ).W ρ) ((b.toTm σ).W ρ) = _
    rw [toTm_W ρ σ a, toTm_W ρ σ b]; simp [evalR, eval]
  | mul a b => by
    show evalR .mul ((a.toTm σ).W ρ) ((b.toTm σ).W ρ) = _
    rw [toTm_W ρ σ a, toTm_W ρ σ b]; simp [evalR, eval]

theorem eval_congr {g g' : Nat → Word} : ∀ e : AExp, e.regsOk = true → (∀ r, r < 32 → g r = g' r) →
    e.eval g = e.eval g'
  | lit _, _, _ => rfl
  | reg r, h, hg => by simp [regsOk] at h; exact hg r h
  | add a b, h, hg => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg, eval_congr b h.2 hg]
  | mul a b, h, hg => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg, eval_congr b h.2 hg]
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

def Spec.cfg (c : Img) (D : DomT) : Cfg Img DomT :=
  ⟨c, D, I.inDom, [(S.h, 1), (S.exit, 1)], dec, resolveP dec⟩

/-- One path end of the unit's exploration. -/
def Spec.endOk (o : Rel.Side × Path) : Bool :=
  let σh := S.start
  unitWrites I dec S.zone (S.cells.map (·.toTm σh)) (Rel.base σh.mem) [o] &&
    match o.1.pc with
    | some p =>
      if p == S.h then
        checkCut I dec S.C [] o.1 o.1 o.2 &&
          dec o.2 (eqT (S.rank.toTm o.1) (.rop .add (S.rank.toTm σh) (.lit 1))) == some true &&
          dec o.2 (.br .bltu (S.rank.toTm o.1) (S.N.toTm σh)) == some true &&
          dec o.2 (eqT (S.N.toTm o.1) (S.N.toTm σh)) == some true
      else if p == S.exit then
        dec o.2 (eqT (.rop .add (S.rank.toTm σh) (.lit 1)) (S.N.toTm σh)) == some true
      else false
    | none => false

/-- The explored ends of one unit (empty if the exploration fails; `check` rejects that). -/
def Spec.ends (c : Img) (D : DomT) : List (Rel.Side × Path) :=
  (explore I (S.cfg I dec c D) S.fuel [] S.start (factsPath S.C.facts)).getD []

/-- The side's check. -/
def Spec.check (c : Img) (D : DomT) : Bool :=
  S.C.wf && !S.C.retL && S.C.pcR == S.C.pcL && S.C.regsR == S.C.regsL &&
    S.C.slotsR == S.C.slotsL && S.C.memRight == none && !S.C.baseC && !S.C.baseR &&
    S.rank.regsOk && S.N.regsOk && S.cells.all AExp.regsOk && S.exit != S.h &&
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
    (∀ i, i < 32 → ρ.w i = w0 i) ∧ (S.rank.eval (M.reg u)).toNat = k ∧
    (S.N.eval (M.reg u)).toNat = N

def Spec.Exit (S : Spec) (u : M.S) : Prop := M.pc u = S.exit ∧ M.live u

def Spec.addrs (S : Spec) (u : M.S) : List Word := S.cells.map (·.eval (M.reg u))

def Spec.Z (I : Isa Img DomT) (S : Spec) (w0 : Nat → Word) (x : Word) : Prop :=
  (zoneRegion (w0 I.sp) S.zone).mem x

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {S : Spec}

theorem regs_of_rep {ρ : Env} {σ : Rel.Side} {u : M.S} (h : Rep M I.ra ρ σ u) (e : AExp)
    (he : e.regsOk = true) : e.eval (fun r => (Gen.get σ r).W ρ) = e.eval (M.reg u) :=
  AExp.eval_congr e he fun r hr => h.get hr

/-- **One side from its check**: the segment steps and the writes of `Side.Ok`. -/
theorem spec_seg (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (hck : S.check I dec c D = true) (w0 : Nat → Word) (N : Nat) :
    ∀ k u n sf, S.Inv M I w0 N k u → k < N → Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        (∀ x, x ∉ S.addrs M u → ¬ S.Z I w0 x → M.mem u' x = M.mem u x) ∧
        (∃ ρ : Env, (∀ i, i < 32 → ρ.w i = w0 i) ∧ ρ.u = M.uf ∧
          Rep M I.ra (startEnv (M := M) ρ u u) S.start u ∧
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
  refine ⟨u2, m, hm, hrun2, hsteps, ?_, ⟨ρ, hw, huf, hrep, o, hends ▸ ho, hpo, hr2⟩, ?_⟩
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
      rw [AExp.toTm_W, regs_of_rep hrep a (hcells a ha)] at e
      exact List.mem_map.2 ⟨a, ha, e⟩
  -- the rank, N and the cut at the end
  have dB : ∀ t, dec o.2 t = some true → t.B ρs = true := fun t h => hdec ρs o.2 t true h hpo
  have evS : ∀ e : AExp, e.regsOk = true → (e.toTm S.start).W ρs = e.eval (M.reg u) :=
    fun e he => by rw [AExp.toTm_W]; exact regs_of_rep hrep e he
  have evE : ∀ e : AExp, e.regsOk = true → (e.toTm o.1).W ρs = e.eval (M.reg u2) :=
    fun e he => by rw [AExp.toTm_W]; exact regs_of_rep hr2 e he
  have hN64 : N < 2 ^ 64 := hN ▸ (S.N.eval (M.reg u)).isLt
  have succNat : ∀ a : Word, a.toNat = k → (a + 1).toNat = k + 1 := fun a ha => by
    rw [BitVec.toNat_add, ha]; simp; omega
  have plusOne : dec o.2 (eqT (.rop .add (S.rank.toTm S.start) (.lit 1)) (S.N.toTm S.start)) = some true →
      k + 1 = N := fun h => by
    have := dB _ h
    rw [eqT_B, beq_iff_eq] at this
    change evalR .add ((S.rank.toTm S.start).W ρs) 1 = _ at this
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
      have hrank : (S.rank.eval (M.reg u2)).toNat = k + 1 := by
        have := dB _ hr1
        rw [eqT_B, beq_iff_eq, evE _ hrk] at this
        change _ = evalR .add ((S.rank.toTm S.start).W ρs) 1 at this
        rw [evS _ hrk] at this; simp only [evalR] at this
        rw [this, succNat _ hk]
      have hlt : k + 1 < N := by
        have := dB _ hlt1
        rw [show Tm.br .bltu (S.rank.toTm o.1) (S.N.toTm S.start) =
          NLemma.ltT (S.rank.toTm o.1) (S.N.toTm S.start) from rfl, NLemma.ltT_B, evE _ hrk, evS _ hNk,
          hrank, hN] at this
        simpa using this
      have hNn : (S.N.eval (M.reg u2)).toNat = N := by
        have := dB _ hNe
        rw [eqT_B, beq_iff_eq, evE _ hNk, evS _ hNk] at this
        rw [this, hN]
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
      refine ⟨ρs.cutUsing (pin S.C [] o.1 o.1) (S.C.memories o.1 o.1), ?_, ?_, ?_, ?_, hrank, hNn⟩
      · rw [era]; have : ρs.w I.ra = ρ.w I.ra := rfl; rw [← this]; exact hch
      · rw [era]; exact hret
      · simp [Env.cutUsing, ρs, startEnv, huf]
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
