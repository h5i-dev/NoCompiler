import NoCompiler.Rel.Summary.Map
import NoCompiler.Rel.Summary.SumJump
import NoCompiler.Rel.Symbolic.Decision.Table.Linear

/-!
# Map jumps: a buffer-filling loop inside a unit, passed by its summary

A unit's exploration that reaches the head of a map loop (a `MapSpec`, checked on its own:
Rel/Reorder/Map.lean) does not explore the loop. It checks the loop's head cut at the explored
state `oA` and that the counter starts at `k0` (`MapSpec.jumpOk`), and continues from the loop's
exit (`MapSpec.cont`): the exit cut's registers with its fixed variables replaced by the terms
they have at the head, the other registers fresh variables, and as memory the head's stores
over a fresh memory variable `fb d` (`rebase`). The fresh memory holds what the loop leaves
(`MapSpec.Fact`: the head's memory outside the buffer, the stored words in it); the head's
stores, all outside the buffer (checked), keep their values on top of it, so loads after the jump
still resolve them.
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

/-- A store chain over `X` in place of its innermost memory. -/
def rebase (X : Tm) : Tm → Tm
  | .st w m a v => .st w (rebase X m) a v
  | _ => X

/-- The stores of `t` cover the byte `y`. -/
def covers (ρ : Env) (t : Tm) (y : Word) : Bool :=
  (stores t).any fun p => decide ((y - p.1.W ρ).toNat < p.2)

theorem rebase_M (ρ : Env) (X : Tm) (y : Word) : ∀ t : Tm, (stores t).all (·.2 ≤ 8) = true →
    (rebase X t).M ρ y = if covers ρ t y then t.M ρ y else X.M ρ y
  | .st w m a v, h => by
    simp only [stores, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := rebase_M ρ X y m h.2
    simp only [rebase, Tm.M_st, covers, stores, List.any_cons, Bool.or_eq_true, decide_eq_true_eq]
    rw [NoCompiler.Machine.Bytes.writeLE_apply _ _ _ (by omega),
      NoCompiler.Machine.Bytes.writeLE_apply _ _ _ (by omega)]
    by_cases hy : (y - a.W ρ).toNat < w
    · simp only [hy, ite_true, true_or]
    · simp only [hy, ite_false, false_or]
      rw [ih]; rfl
  | .var _, _ | .hv .., _ | .lit _, _ | .rop .., _ | .rwop .., _ | .uop .., _ | .sh .., _
  | .shw .., _ | .ld .., _ | .b2w _, _ | .blit _, _ | .br .., _ | .bnot _, _ | .mvar _, _
  | .ite .., _ | .uf .., _ => by
    simp [rebase, covers, stores]

/-- **Rebasing, sound.** Over a memory that agrees with `t`'s outside a region its stores miss,
    `t`'s stores give that memory. -/
theorem rebase_eq (ρ : Env) (X t : Tm) (out : Word → Prop) (h8 : (stores t).all (·.2 ≤ 8) = true)
    (hX : ∀ y, out y → X.M ρ y = t.M ρ y)
    (hs : ∀ p ∈ stores t, ∀ y, (y - p.1.W ρ).toNat < p.2 → out y) : (rebase X t).M ρ = X.M ρ := by
  funext y
  rw [rebase_M ρ X y t h8]
  split
  · rename_i hc
    obtain ⟨p, hp, hy⟩ := List.any_eq_true.1 hc
    exact (hX y (hs p hp y (of_decide_eq_true hy))).symm
  · rfl

theorem stores_under {k : Nat} : ∀ t : Tm, t.under k = true → ∀ p ∈ stores t, p.1.under k = true
  | .st w m a v, h, p, hp => by
    simp only [Tm.under, Bool.and_eq_true] at h
    simp only [stores, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1.2
    · exact stores_under m h.1.1 p hp
  | .var _, _, _, hp | .hv .., _, _, hp | .lit _, _, _, hp | .rop .., _, _, hp
  | .rwop .., _, _, hp | .uop .., _, _, hp | .sh .., _, _, hp | .shw .., _, _, hp
  | .ld .., _, _, hp | .b2w _, _, _, hp | .blit _, _, _, hp | .br .., _, _, hp
  | .bnot _, _, _, hp | .mvar _, _, _, hp | .ite .., _, _, hp | .uf .., _, _, hp => by
    simp [stores] at hp

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (J : MapSpec)

/-- The loop's variables at its head, from the explored state `oA`. -/
def MapSpec.bEnv (oA : Rel.Side) (ρ : Env) : Env :=
  ρ.cutUsing (pin J.C [] oA oA) (J.C.memories oA oA)

/-- A head term at the explored state `oA`. -/
def MapSpec.subT (oA : Rel.Side) (t : Tm) : Tm :=
  substUsing (pin J.C [] oA oA) (J.C.memories oA oA) t

/-- **What a map jump leaves**: the `d`-th jump's fresh memory is the head's outside the buffer,
    the stored words in it; the buffer does not wrap. -/
def MapSpec.Fact (d : Nat) (oA : Rel.Side) (ρ : Env) : Prop :=
  J.Mem (J.bEnv oA ρ) (J.NN (J.bEnv oA ρ)) (ρ.m (fb d)) ∧
    (J.base.W (J.bEnv oA ρ)).toNat + 8 * (J.NN (J.bEnv oA ρ)).toNat < 2 ^ 64

/-- The exit cut's variables at the continuation: the fixed ones as pinned at the head. -/
def MapSpec.θE (oA : Rel.Side) (v : Nat) : Option Tm :=
  if v ∈ J.fixed then pin J.C [] oA oA v else none

/-- The memory at the continuation: the head's stores over the fresh memory. -/
def memT (d : Nat) (oA : Rel.Side) : Tm := rebase (.mvar (fb d)) oA.mem

def MapSpec.μE (d : Nat) (oA : Rel.Side) (j : Nat) : Option Tm :=
  if j = J.E.mem then some (memT d oA) else none

/-- The continuation: the exit with the head's terms. -/
def MapSpec.cont (d : Nat) (oA : Rel.Side) : Rel.Side :=
  ⟨some J.E.pcL, fun r => match J.E.regsL.find? (fun q => q.1.val == r) with
    | some q => substUsing (J.θE oA) (J.μE d oA) q.2
    | none => .var (fb d + 1 + r), memT d oA⟩

/-- The continuation's path: the path so far and the exit cut's facts. -/
def MapSpec.contPath (d : Nat) (oA : Rel.Side) (P : Path) : Path :=
  P ++ factsPath (J.E.facts.map (substUsing (J.θE oA) (J.μE d oA)))

/-- What the fact needs to stay the same when variables from `fb d` on change. -/
def MapSpec.stable (d : Nat) (oA : Rel.Side) : Bool :=
  J.C.vars.all (fun v => match pin J.C [] oA oA v with
    | some t => t.under (fb d) && isWT t | none => false) &&
    (J.C.base oA oA).under (fb d) && (J.C.base oA oA).isM && !J.C.keepMemL &&
    J.C.memRight == none && !J.C.baseC && !J.C.baseR &&
    Tm.within (J.k :: J.fixed) J.C.mem J.h && Tm.within J.fixed J.C.mem J.base &&
    Tm.within J.fixed J.C.mem J.N && Tm.within J.fixed J.C.mem J.k0 &&
    J.fixed.all J.C.vars.contains

/-- The `w` bytes at `a` miss the buffer, under `P`. -/
def MapSpec.missOk (oA : Rel.Side) (P : Path) (a : Tm) (w : Nat) : Bool :=
  let base := J.subT oA J.base
  let finish := J.subT oA J.endT
  let last := NLemma.addT a (.lit (BitVec.ofNat 64 (w - 1)))
  (decide (w ≤ 8) && dec P (NLemma.leT a last) == some true &&
    (dec P (NLemma.ltT last base) == some true || dec P (NLemma.leT finish a) == some true)) ||
    (List.range w).all fun i =>
      let y := NLemma.addT a (.lit (BitVec.ofNat 64 i))
      dec P (NLemma.ltT y base) == some true || dec P (NLemma.leT finish y) == some true

theorem MapSpec.missOk_byte {oA : Rel.Side} {P : Path} {a : Tm} {w : Nat}
    (hdec : DecSound dec) (h : J.missOk dec oA P a w = true) {ρ : Env}
    (hP : P.Holds ρ) {i : Nat} (hi : i < w) :
    let byte := (NLemma.addT a (.lit (BitVec.ofNat 64 i))).W ρ
    byte.toNat < ((J.subT oA J.base).W ρ).toNat ∨
      ((J.subT oA J.endT).W ρ).toNat ≤ byte.toNat := by
  simp only [MapSpec.missOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hw, noWrap⟩, bounds⟩ | bytes
  · have ha := (a.W ρ).isLt
    have noWrap := hdec ρ P _ true noWrap hP
    rw [NLemma.leT_B, decide_eq_true_eq, NLemma.addT_W] at noWrap
    change (a.W ρ).toNat ≤ ((a.W ρ).toNat + (w - 1) % 2 ^ 64) % 2 ^ 64 at noWrap
    rw [Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64)] at noWrap
    have fits : (a.W ρ).toNat + (w - 1) < 2 ^ 64 := by
      apply Classical.byContradiction
      intro outside
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at noWrap
      omega
    have lastNat : ((NLemma.addT a (.lit (BitVec.ofNat 64 (w - 1)))).W ρ).toNat =
        (a.W ρ).toNat + (w - 1) := by
      rw [NLemma.addT_W]
      change ((a.W ρ).toNat + (w - 1) % 2 ^ 64) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64), Nat.mod_eq_of_lt fits]
    have byteNat : ((NLemma.addT a (.lit (BitVec.ofNat 64 i))).W ρ).toNat = (a.W ρ).toNat + i := by
      rw [NLemma.addT_W]
      change ((a.W ρ).toNat + i % 2 ^ 64) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [byteNat]
    rcases bounds with before | after
    · have before := hdec ρ P _ true before hP
      rw [NLemma.ltT_B, decide_eq_true_eq, lastNat] at before
      exact Or.inl (by omega)
    · have after := hdec ρ P _ true after hP
      rw [NLemma.leT_B, decide_eq_true_eq] at after
      exact Or.inr (by omega)
  · have atByte := List.all_eq_true.1 bytes i (List.mem_range.2 hi)
    rcases Bool.or_eq_true_iff.1 atByte with before | after
    · have hb := hdec ρ P _ true (beq_iff_eq.1 before) hP
      rw [NLemma.ltT_B, decide_eq_true_eq] at hb
      exact Or.inl hb
    · have ha := hdec ρ P _ true (beq_iff_eq.1 after) hP
      rw [NLemma.leT_B, decide_eq_true_eq] at ha
      exact Or.inr ha

/-- The jump at an explored state `oA` (at the loop's head) with path `P`, as the `d`-th jump. -/
def MapSpec.jumpOk (c : Img) (D : DomT) (d : Nat) (oA : Rel.Side) (P : Path) : Bool :=
  J.check I dec c D && J.E.slotsL.isEmpty && J.E.vars.all J.fixed.contains &&
    J.E.regsL.all (fun q => Tm.within J.E.vars J.E.mem q.2) &&
    J.E.facts.all (Tm.within J.E.vars J.E.mem) &&
    checkCut I dec J.C [] oA oA P &&
    eqUnder dec 4 P (J.subT oA (.var J.k)) (J.subT oA J.k0) &&
    dec P (.br .bltu (J.subT oA J.k0) (J.subT oA J.N)) == some true &&
    P.all (fun q => q.1.under (fb d)) && oA.mem.under (fb d) && oA.mem.isM && J.stable d oA &&
    (stores oA.mem).all (fun p => decide (p.2 ≤ 8) && J.missOk dec oA P p.1 p.2)

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {J : MapSpec}

/-- What `stable` gives about the head valuation. -/
theorem MapSpec.bEnv_agree {d : Nat} {oA : Rel.Side} (hs : J.stable d oA = true) {ρ ρ' : Env}
    (h : Agree (fb d) ρ ρ') :
    (∀ i, (i < 32 ∨ i ∈ J.fixed) → (J.bEnv oA ρ').w i = (J.bEnv oA ρ).w i) ∧
      (J.bEnv oA ρ').m J.C.mem = (J.bEnv oA ρ).m J.C.mem ∧ (J.bEnv oA ρ').u = (J.bEnv oA ρ).u := by
  unfold MapSpec.stable at hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpins, hbase⟩, -⟩, hkeep⟩, hmr⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hfixC⟩ := hs
  have hvar : ∀ v ∈ J.C.vars, (J.bEnv oA ρ').w v = (J.bEnv oA ρ).w v := fun v hv => by
    have := hpins v hv
    simp only [MapSpec.bEnv, Env.cutUsing]
    split
    · rename_i t ht; rw [ht] at this; simp only [Bool.and_eq_true] at this; exact h.W t this.1
    · rename_i ht; rw [ht] at this; cases this
  refine ⟨fun i hi => ?_, ?_, by simp [MapSpec.bEnv, Env.cutUsing, h.u]⟩
  · by_cases hc : i ∈ J.C.vars
    · exact hvar i hc
    · rcases hi with hi | hi
      · simp only [MapSpec.bEnv, Env.cutUsing, pin_none hc]
        exact h.w i (by unfold fb; omega)
      · exact absurd (hfixC i hi) hc
  · simp only [MapSpec.bEnv, Env.cutUsing, Cut.memories, hmr, hkeep]
    simp only [ite_false, beq_self_eq_true, ite_true, Bool.false_eq_true]
    exact h.M _ hbase

/-- A map jump whose head bindings are checked preserves substitution semantics. -/
theorem MapSpec.subT_eval {d : Nat} {oA : Rel.Side} (stable : J.stable d oA = true)
    (ρ : Env) (t : Tm) : (J.subT oA t).eval ρ = t.eval (J.bEnv oA ρ) := by
  simp only [MapSpec.stable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at stable
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pins, _⟩, mem⟩, _⟩, right⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := stable
  have pinWords : ∀ i t, pin J.C [] oA oA i = some t → isWT t = true := by
    apply pin_isW
    apply List.all_eq_true.2
    intro i hi
    have checked := pins i hi
    cases result : pin J.C [] oA oA i with
    | none => simp only [result] at checked; cases checked
    | some t => simp only [result] at checked ⊢; exact (Bool.and_eq_true_iff.mp checked).2
  exact substUsing_eval' ρ pinWords (cutMemories_isM mem (by simp [right])) t

/-- Read the same bytes on either side of a checked map jump if they miss its buffer. -/
theorem MapSpec.read_miss {d : Nat} {oA : Rel.Side} {P : Path} {ρ : Env}
    {a : Tm} {w : Nat} (hdec : DecSound dec) (hP : P.Holds ρ)
    (stable : J.stable d oA = true) (fact : J.Fact d oA ρ)
    (miss : J.missOk dec oA P a w = true) :
    readLE (ρ.m (fb d)) (a.W ρ) w = readLE ((J.bEnv oA ρ).m J.C.mem) (a.W ρ) w := by
  have value (t : Tm) : (J.subT oA t).W ρ = t.W (J.bEnv oA ρ) := by
    unfold Tm.W
    rw [J.subT_eval stable]
  have endValue : (J.subT oA J.endT).W ρ =
      J.base.W (J.bEnv oA ρ) + 8 * J.NN (J.bEnv oA ρ) := by
    rw [value]; rfl
  let base := (J.base.W (J.bEnv oA ρ)).toNat
  let size := 8 * (J.NN (J.bEnv oA ρ)).toNat
  have endFits : base + size < 2 ^ 64 := fact.2
  have sizeExact : (8 * J.NN (J.bEnv oA ρ)).toNat = size := by
    rw [BitVec.toNat_mul]; change size % 2 ^ 64 = size
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left size base) endFits)
  have endNat : ((J.subT oA J.endT).W ρ).toNat = base + size := by
    rw [endValue, BitVec.toNat_add, sizeExact, Nat.mod_eq_of_lt endFits]
  apply Machine.readLE_congr
  intro i hi
  have bounds := J.missOk_byte dec hdec miss hP hi
  change (a.W ρ + BitVec.ofNat 64 i).toNat < ((J.subT oA J.base).W ρ).toNat ∨
    ((J.subT oA J.endT).W ρ).toNat ≤ (a.W ρ + BitVec.ofNat 64 i).toNat at bounds
  let byte := a.W ρ + BitVec.ofNat 64 i
  change byte.toNat < ((J.subT oA J.base).W ρ).toNat ∨
    ((J.subT oA J.endT).W ρ).toNat ≤ byte.toNat at bounds
  rw [value, endNat] at bounds
  change byte.toNat < base ∨ base + size ≤ byte.toNat at bounds
  apply fact.1.1 byte
  change size ≤ _
  have byteFits := byte.isLt
  rcases bounds with earlier | later
  · rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_sub, show 2 ^ 64 - base + byte.toNat =
      (byte.toNat - base) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- A signed array read uses the same bytes before and after a checked map. -/
def MapSpec.arrayLoadOk (oA : Rel.Side) (P : Path) (mem base count addr index : Tm) : Bool :=
  arrayIndexOk dec P base count addr index && J.missOk dec oA P addr 4 &&
    eqUnder dec 1 P (.ld .lw (J.subT oA (.mvar J.C.mem)) addr) (.ld .lw mem addr)

theorem MapSpec.arrayLoadBounds {d : Nat} {oA : Rel.Side} {P : Path} {ρ : Env}
    {mem base count addr index : Tm} {lo hi : Word} (hdec : DecSound dec) (hP : P.Holds ρ)
    (stable : J.stable d oA = true) (fact : J.Fact d oA ρ)
    (checked : J.arrayLoadOk (dec := dec) oA P mem base count addr index = true)
    (array : SignedWordArray (mem.M ρ) (base.W ρ) (count.W ρ) lo.toInt hi.toInt) :
    (arrayWordBounds (.mvar (fb d)) addr lo hi).Holds ρ := by
  simp only [MapSpec.arrayLoadOk, Bool.and_eq_true] at checked
  obtain ⟨⟨indexOk, miss⟩, sourceOk⟩ := checked
  have same := NoCompiler.Rel.loadVal_congr .lw (J.read_miss hdec hP stable fact miss)
  have source := eqUnder_sound hdec 1 _ _ _ sourceOk hP
  have memory : (J.subT oA (.mvar J.C.mem)).M ρ = (J.bEnv oA ρ).m J.C.mem := by
    unfold Tm.M
    rw [J.subT_eval stable]
    rfl
  change loadVal .lw ((J.subT oA (.mvar J.C.mem)).M ρ) (addr.W ρ) =
    loadVal .lw (mem.M ρ) (addr.W ρ) at source
  rw [memory] at source
  apply wordBounds_sound
  change lo.toInt ≤ (loadVal .lw (ρ.m (fb d)) (addr.W ρ)).toInt ∧
    (loadVal .lw (ρ.m (fb d)) (addr.W ρ)).toInt ≤ hi.toInt
  rw [same, source]
  exact arrayIndexOk_sound hdec hP indexOk array

/-- The fact at a valuation that agrees below `fb d`, its fresh memory `m`. -/
theorem MapSpec.fact_of {d : Nat} {oA : Rel.Side} (hs : J.stable d oA = true) {ρ ρ' : Env}
    (h : Agree (fb d) ρ ρ') {m : Word → Byte}
    (hf : J.Mem (J.bEnv oA ρ) (J.NN (J.bEnv oA ρ)) m ∧
      (J.base.W (J.bEnv oA ρ)).toNat + 8 * (J.NN (J.bEnv oA ρ)).toNat < 2 ^ 64)
    (hmd : ρ'.m (fb d) = m) : J.Fact d oA ρ' := by
  obtain ⟨hw, hm, hu⟩ := J.bEnv_agree hs h
  have hs' := hs
  unfold MapSpec.stable at hs'
  simp only [Bool.and_eq_true, List.all_eq_true] at hs'
  obtain ⟨⟨⟨⟨⟨-, hhw⟩, hbw⟩, hNw⟩, hkw⟩, -⟩ := hs'
  have hB : J.base.W (J.bEnv oA ρ') = J.base.W (J.bEnv oA ρ) := Tm.W_within hw hm hu _ hbw
  have hN : J.N.W (J.bEnv oA ρ') = J.N.W (J.bEnv oA ρ) := Tm.W_within hw hm hu _ hNw
  have hK : J.k0.W (J.bEnv oA ρ') = J.k0.W (J.bEnv oA ρ) := Tm.W_within hw hm hu _ hkw
  have hNN : J.NN (J.bEnv oA ρ') = J.NN (J.bEnv oA ρ) := by unfold MapSpec.NN; rw [hN, hK]
  have hH : ∀ i, J.H (J.bEnv oA ρ') i = J.H (J.bEnv oA ρ) i := fun i => by
    unfold MapSpec.H
    apply Tm.W_within (vs := J.k :: J.fixed) (mv := J.C.mem)
      (ρ := { J.bEnv oA ρ' with w := fun j => if j = J.k then i else (J.bEnv oA ρ').w j })
      (ρ' := { J.bEnv oA ρ with w := fun j => if j = J.k then i else (J.bEnv oA ρ).w j }) _ hm hu _ hhw
    intro v hv
    by_cases hvk : v = J.k
    · simp [hvk]
    · simp only [hvk, ite_false]
      rcases hv with hv | hv
      · exact hw v (Or.inl hv)
      · exact hw v (Or.inr (by simpa [hvk] using hv))
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  refine ⟨⟨fun y hy => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [hmd, hm]; rw [hNN, hB] at hy; exact h1 y hy
  · rw [hmd, hB, hK, hH]; rw [hNN] at hi; exact h2 i hi
  · rw [hB, hNN]; exact h3

theorem MapSpec.fact_congr {d : Nat} {oA : Rel.Side} (hs : J.stable d oA = true) {ρ ρ' : Env}
    (h : Agree (fb d + 1) ρ ρ') (hf : J.Fact d oA ρ) : J.Fact d oA ρ' :=
  J.fact_of hs (h.mono (by omega)) hf (h.m _ (by omega))

/-- The valuation after a map jump: the exit state's registers as fresh variables, its memory
    as the fresh memory variable. -/
def mapEnv (M : Mach Img DomT) (d : Nat) (ρ : Env) (uE : M.S) : Env :=
  { ρ with w := fun i => if fb d < i then Gen.regN (M := M) uE (i - fb d - 1) else ρ.w i,
           m := fun j => if j = fb d then M.mem uE else ρ.m j }

/-- **A map jump, sound.** From the explored state at the loop's head (whose path holds), the
    run reaches the loop's exit; a valuation that agrees with the head's below `fb d` represents
    the continuation there, its path holds, and the fresh memory is what the loop leaves. -/
theorem MapSpec.jump_sound (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT} {d : Nat}
    {oA : Rel.Side} {P : Path} (hj : J.jumpOk I dec c D d oA P = true) (hpc : oA.pc = some J.hd)
    (w0 : Nat → Word) {ρ : Env} (hw : ∀ i, i < 32 → ρ.w i = w0 i) (hu : ρ.u = M.uf)
    (hret : M.retOk (ρ.w I.ra)) {uJ : M.S} (hrep : Rep M I.ra ρ oA uJ) (hP : P.Holds ρ)
    {n : Nat} {sf : M.S} (hrun : Core.Run.N (M.step c) (M.inD D) n uJ sf) :
    ∃ uE m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m uE sf ∧
      Core.Steps (M.step c) (M.inD D) uJ uE ∧ ∃ ρ' : Env, Agree (fb d) ρ ρ' ∧
        Rep M I.ra ρ' (J.cont d oA) uE ∧ (J.contPath d oA P).Holds ρ' ∧ J.Fact d oA ρ' := by
  unfold MapSpec.jumpOk at hj
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff,
    List.contains_iff_mem, decide_eq_true_eq] at hj
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hck, hEsl⟩, hEvars⟩, hEregs⟩, hEfacts⟩, hcut⟩, hk0eq⟩, hk0N⟩, hPb⟩, hmb⟩, hmM⟩,
    hst⟩, hsto⟩ := hj
  have hck' := hck
  unfold MapSpec.check at hck'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true, List.contains_iff_mem] at hck'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hretL⟩, hpcR⟩, -⟩, hslL⟩, -⟩, hmemR⟩, hbC⟩,
    hbR⟩, hkeep⟩, hEwf⟩, hEret⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hfixC⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hck'
  have hvars32 : ∀ (C : Cut), C.wf = true → ∀ i, i < 32 → i ∉ C.vars := fun C hwf i hi hm => by
    simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    have := hwf.1.1.1.1.1.1.1 i hm; omega
  have hpcLo : J.C.pcLo = some J.hd := by simp [Cut.pcLo, hretL, MapSpec.hd]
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
  have hsub : ∀ t, (J.subT oA t).W ρ = t.W ρb := fun t => by
    show ((substUsing _ _ t).eval ρ).W = _
    rw [substUsing_eval' ρ hθ hμ]; rfl
  have hbw : ∀ i, i < 32 → ρb.w i = w0 i := fun i hi => by
    simp only [ρb, MapSpec.bEnv, Env.cutUsing, pin_none (hvars32 _ hwf i hi)]; exact hw i hi
  have hbu : ρb.u = M.uf := by simp [ρb, MapSpec.bEnv, Env.cutUsing, hu]
  have hbra : ρb.w I.ra = ρ.w I.ra := by
    simp only [ρb, MapSpec.bEnv, Env.cutUsing, pin_none (hvars32 _ hwf _ hI.ra_lt)]
  have hk0 : ρb.w J.k = J.k0.W ρb := by
    have := eqUnder_sound hdec 4 _ _ _ hk0eq hP
    rw [hsub, hsub] at this; exact this
  have hinv : J.Inv M I w0 ρb 0 uJ :=
    ⟨ρb, by rw [hbra]; exact hch, by rw [hbra]; exact hret, hbu, hbw, by rw [hk0]; simp,
      fun _ _ => rfl, fun _ _ => rfl, fun i hi => by rw [BitVec.lt_def] at hi; simp at hi⟩
  have hNN : (0 : Word) < J.NN ρb := by
    have := hdec ρ P _ true hk0N hP
    rw [show Tm.br .bltu (J.subT oA J.k0) (J.subT oA J.N) =
      NLemma.ltT (J.subT oA J.k0) (J.subT oA J.N) from rfl, NLemma.ltT_B, hsub, hsub] at this
    have h := of_decide_eq_true this
    unfold MapSpec.NN; bv_omega
  obtain ⟨uE, m, hm, hrunE, hstE, hex, hB⟩ :=
    map_sound hI hdec hck w0 ρb hbu hbw _ 0 uJ n sf rfl hNN hinv hrun
  obtain ⟨ρE, hcE, -, huE, hwE, hfixE, hmemE⟩ := hex
  obtain ⟨hEpc, -, hElive, -, hExi, -, hEregL, -, hEmemL, -, hEfactsH⟩ := hcE
  refine ⟨uE, m, hm, hrunE, hstE, ?_⟩
  let ρ' := mapEnv M d ρ uE
  have hag : Agree (fb d) ρ ρ' :=
    ⟨fun i hi => by simp [ρ', mapEnv, show ¬ fb d < i by omega], rfl,
      fun j hj => by simp [ρ', mapEnv, show j ≠ fb d by omega], rfl⟩
  -- the head's memory, as the loop sees it
  have hCm : ρb.m J.C.mem = oA.mem.M ρ := by
    simp only [ρb, MapSpec.bEnv, Env.cutUsing, Cut.memories, hmemR, hkeep, Cut.base, hbC, hbR]
    simp
  -- the continuation's memory is the exit state's
  have hmT : (memT d oA).M ρ' = M.mem uE := by
    unfold memT
    have hfresh : (Tm.mvar (fb d)).M ρ' = M.mem uE := by simp [ρ', mapEnv]
    rw [rebase_eq ρ' (.mvar (fb d)) oA.mem
      (fun y => 8 * (J.NN ρb).toNat ≤ (y - J.base.W ρb).toNat)
      (List.all_eq_true.2 fun p hp => decide_eq_true (hsto p hp).1) ?_ ?_, hfresh]
    · intro y hy
      rw [hfresh, hmemE.1 y hy, hCm, hag.M _ hmb]
    · intro p hp y hy
      have hpu := stores_under _ hmb p hp
      rw [hag.W _ hpu] at hy
      have hi := J.missOk_byte dec hdec (hsto p hp).2 hP
        (show (y - p.1.W ρ).toNat < p.2 from hy)
      have hyW : (Tm.rop .add p.1 (.lit (BitVec.ofNat 64 (y - p.1.W ρ).toNat))).W ρ = y := by
        show evalR .add (p.1.W ρ) (BitVec.ofNat 64 (y - p.1.W ρ).toNat) = y
        simp only [evalR, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      have hbl := (J.base.W ρb).isLt
      have hEndW : (J.subT oA J.endT).W ρ = J.base.W ρb + 8 * J.NN ρb := by
        rw [hsub]; rfl
      have h8N : (8 * J.NN ρb).toNat = 8 * (J.NN ρb).toNat := by
        rw [BitVec.toNat_mul]; simp; omega
      dsimp only [NLemma.addT] at hi
      rw [hyW] at hi
      rcases hi with hyb | hey
      · rw [hsub] at hyb
        show 8 * (J.NN ρb).toNat ≤ (y - J.base.W ρb).toNat
        rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [hEndW] at hey
        rw [BitVec.toNat_add, h8N, Nat.mod_eq_of_lt hB] at hey
        show 8 * (J.NN ρb).toNat ≤ (y - J.base.W ρb).toNat
        rw [BitVec.toNat_sub, show 2 ^ 64 - (J.base.W ρb).toNat + y.toNat =
          (y.toNat - (J.base.W ρb).toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by have := y.isLt; omega)]
        omega
  have hmE : ρE.m J.E.mem = M.mem uE := by
    rw [hEmemL]; simp only [Cut.memL, cutMem, hEsl, List.foldr_nil]; rfl
  -- the exit cut's variables
  have hθE : ∀ i t, J.θE oA i = some t → isWT t = true := fun i t h => by
    unfold MapSpec.θE at h
    split at h
    · exact hθ _ _ h
    · cases h
  have hμE : ∀ j t, J.μE d oA j = some t → t.isM = true := fun j t h => by
    unfold MapSpec.μE at h; split at h
    · cases h
      unfold memT
      cases hmo : oA.mem <;> simp_all [rebase, Tm.isM]
    · cases h
  have hagE : ∀ i, (i < 32 ∨ i ∈ J.E.vars) →
      ρE.w i = (ρ'.cutUsing (J.θE oA) (J.μE d oA)).w i := by
    intro i hi
    rcases hi with hi | hi
    · have hf : i ∉ J.fixed := fun h => hvars32 _ hwf i hi (hfixC i h)
      simp only [Env.cutUsing, MapSpec.θE, hf, ite_false]
      rw [hwE i hi, hag.w i (by unfold fb; omega), hw i hi]
    · have hf : i ∈ J.fixed := hEvars i hi
      have hiC := hfixC i hf
      have hpi := List.all_eq_true.1 hvarsC i hiC
      simp only [Env.cutUsing, MapSpec.θE, hf, ite_true]
      split
      · rename_i t ht
        rw [hfixE i hf hi]
        have hsb := hst
        unfold MapSpec.stable at hsb
        simp only [Bool.and_eq_true, List.all_eq_true] at hsb
        have hb := hsb.1.1.1.1.1.1.1.1.1.1.1 i hiC
        rw [ht] at hb
        simp only [Bool.and_eq_true] at hb
        rw [hag.W t hb.1]
        simp only [ρb, MapSpec.bEnv, Env.cutUsing, ht]
      · rename_i ht; rw [ht] at hpi; cases hpi
  have hmE' : ρE.m J.E.mem = (ρ'.cutUsing (J.θE oA) (J.μE d oA)).m J.E.mem := by
    simp only [Env.cutUsing, MapSpec.μE, ite_true]; rw [hmE, hmT]
  have huE' : ρE.u = (ρ'.cutUsing (J.θE oA) (J.μE d oA)).u := by
    simp [Env.cutUsing, ρ', mapEnv, huE, hu]
  have hsubW : ∀ t, Tm.within J.E.vars J.E.mem t = true →
      (substUsing (J.θE oA) (J.μE d oA) t).eval ρ' = t.eval ρE := fun t ht => by
    rw [substUsing_eval' ρ' hθE hμE]
    exact (Tm.eval_within hagE hmE' huE' t ht).symm
  refine ⟨ρ', hag, ⟨?_, hElive, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show M.pc uE = J.E.pcL
    simpa [Cut.pcLo, hEret] using hEpc
  · intro r hr
    simp only [Gen.get, MapSpec.cont]
    split
    · rename_i q hq
      have hmq := List.mem_of_find?_eq_some hq
      have he := List.find?_some hq
      simp only [beq_iff_eq] at he
      rw [← he, hEregL q hmq, Tm.W, Tm.W, hsubW q.2 (hEregs q hmq)]
    · simp [Tm.W, Tm.eval, ρ', mapEnv, Gen.regN, hr, show fb d < fb d + 1 + r by omega,
        show fb d + 1 + r - fb d - 1 = r by omega]
  · intro k _ hb
    simp only [Gen.get, MapSpec.cont] at hb
    split at hb
    · rename_i q hq
      have he := List.find?_some hq
      simp only [beq_iff_eq] at he
      have := q.1.isLt; omega
    · simp [Tm.isB] at hb
  · show M.mem uE = (memT d oA).M ρ'
    rw [hmT]
  · apply M.xrep_init _ _ _ hExi
    intro r hr
    have hn : J.E.regsL.find? (fun q => q.1.val == r) = none := by
      rw [List.find?_eq_none]; intro q _; have := q.1.isLt; simp only [beq_iff_eq]; omega
    have hc : (J.cont d oA).regs r = .var (fb d + 1 + r) := by simp only [MapSpec.cont, hn]
    rw [hc]
    refine ⟨(fun w h => by cases h), ?_⟩
    simp [Tm.W, Tm.eval, ρ', mapEnv, Gen.regN, show fb d < fb d + 1 + r by omega,
      show fb d + 1 + r - fb d - 1 = r by omega, show ¬ r < 32 by omega, show 64 ≤ r from hr]
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hag.holds (List.all_eq_true.2 hPb) hP q hq
    · refine factsPath_holds (fun f hf => ?_) q hq
      obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
      rw [Tm.B, hsubW f0 (hEfacts f0 hf0), ← Tm.B]
      exact hEfactsH f0 hf0
  · exact J.fact_of hst hag ⟨hmemE, hB⟩ (by simp [ρ', mapEnv])

end

end NoCompiler.Rel.Reorder
