import NoCompiler.Rel.Reorder.Pair
import NoCompiler.Rel.Reorder.Level

/-!
# The value a unit leaves at its cells

`Spec.valOk vals`: at every explored end of a unit, the byte at the `i`-th cell (its address at
the head) is the term `vals[i]` under the end's path. The terms range over the head's valuation:
the cut's variables, the entry registers, the head memory, and the jumps' results (`fb d`, their
folds). `val_sound`: after a segment from `u` to `u'`, the byte at a cell of `u` is its term under
a valuation that represents the head at `u` and gives the jumps on the way their folds.
`spec_level`: one side's `level_sound` from `Spec.check`, `visitOk` and a closed form of each
out byte (`hval`, over the start memory; the hand part).
-/

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (S : Spec)

/-- Check cell values on the supplied ends of a checked segment. -/
def Spec.valAt (vals : List Tm) (ends : List (Rel.Side × Path × List JRec)) : Bool :=
  vals.length == S.cells.length &&
    ends.all fun o => (S.cells.zip vals).all fun p =>
      eqUnder dec 4 o.2.1 (byteAt o.1.mem (S.sT dec p.1) 0) p.2

/-- The cells' values at every explored end. -/
def Spec.valOk (vals : List Tm) (c : Img) (D : DomT) : Bool :=
  vals.length == S.cells.length &&
    (S.ends I dec c D).all fun o => (S.cells.zip vals).all fun p =>
      eqUnder dec 4 o.2 (byteAt o.1.mem (S.sT dec p.1) 0) p.2

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {S : Spec}

/-- Interpret the checked cell value while preserving the jump facts of the segment. -/
theorem Spec.valAt_sound (hdec : DecSound dec) {vals : List Tm}
    {ends : List (Rel.Side × Path × List JRec)} {fact : JRec → Env → Prop}
    (hpre : S.pre I = true) (hv : S.valAt dec vals ends = true) {w0 : Nat → Word}
    {u u' : M.S} (hseg : S.SegEndAt M I ends fact w0 u u') {a : AExp} {v : Tm}
    (hav : (a, v) ∈ S.cells.zip vals) :
    ∃ ρ : Env, (∀ i, i < 32 → ρ.w i = w0 i) ∧ ρ.u = M.uf ∧ Rep M I.ra ρ S.start u ∧
      (factsPath S.C.facts).Holds ρ ∧
      (∃ e ∈ ends, e.2.1.Holds ρ ∧ ∀ r ∈ e.2.2, fact r ρ) ∧
      (∀ B ∈ S.bufs, B.Holds S.C.mem ρ) ∧
      read8 (M.mem u') (a.eval (M.reg u) (M.mem u) fun _ => 0) = v.W ρ := by
  obtain ⟨ρ, hw, hu, hrep, hF, e, he, hP, hr, hJ, hB⟩ := hseg
  refine ⟨ρ, hw, hu, hrep, hF, ⟨e, he, hP, hJ⟩, hB, ?_⟩
  have ha : a ∈ S.cells := (List.of_mem_zip hav).1
  simp only [Spec.pre, Bool.and_eq_true, List.all_eq_true] at hpre
  have hcl := hpre.1.1.2 a ha
  have hta : (S.sT dec a).W ρ = a.eval (M.reg u) (M.mem u) fun _ => 0 := by
    rw [sT_W hdec hF, regs_of_rep hrep _ a hcl]; exact cell_cv a hcl
  simp only [Spec.valAt, Bool.and_eq_true, List.all_eq_true] at hv
  have hq := eqUnder_sound hdec 4 _ _ _ (hv.2 _ he _ hav) hP
  rw [byteAt_W, hta] at hq
  rw [hr.2.2.2.2.1, ← hq]
  simp

/-- **A cell's value after a segment.** -/
theorem Spec.val_sound (hdec : DecSound dec) {c : Img} {D : DomT} {vals : List Tm}
    (hck : S.check I dec c D = true) (hv : S.valOk I dec vals c D = true) {w0 : Nat → Word}
    {u u' : M.S} (hseg : S.SegEnd M I dec c D w0 u u') {a : AExp} {v : Tm}
    (hav : (a, v) ∈ S.cells.zip vals) :
    ∃ ρ : Env, (∀ i, i < 32 → ρ.w i = w0 i) ∧ ρ.u = M.uf ∧ Rep M I.ra ρ S.start u ∧
      (factsPath S.C.facts).Holds ρ ∧
      (∃ e ∈ S.endsJ I dec c D, e.2.1.Holds ρ ∧ ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ) ∧
      (∀ B ∈ S.bufs, B.Holds S.C.mem ρ) ∧
      read8 (M.mem u') (a.eval (M.reg u) (M.mem u) fun _ => 0) = v.W ρ := by
  have hpre : S.pre I = true := (Bool.and_eq_true_iff.mp hck).1
  have values : S.valAt dec vals (S.endsJ I dec c D) = true := by
    simpa [Spec.valOk, Spec.valAt, Spec.ends, List.all_map, Function.comp_def] using hv
  exact Spec.valAt_sound hdec hpre values hseg hav

/-- **One side's level summary from its checks**: `Spec.check` and `visitOk` with a closed form
    `V` of each out byte (`hval`: a visit writes `V` at its cells when its head memory is the
    start's outside out ∪ the write zone). -/
theorem spec_level (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT} {outT lenT : Tm}
    {lim : Nat} (hck : S.check I dec c D = true) (hcc : CallsOk M I.ra (S.cfg I c D))
    (hv : S.visitOk I dec outT lenT lim = true)
    (w0 : Nat → Word) {N : Nat} (hN : 0 < N) {u0 sf : M.S} {n : Nat} (h0 : S.Inv M I w0 N 0 u0)
    (V : Word → Byte)
    (hval : ∀ k u u', S.Inv M I w0 N k u → (S.toSide M I dec c D w0 N).Seg k u u' →
      (∀ y, ¬ (y - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → ¬ S.WZ I w0 y →
        M.mem u y = M.mem u0 y) →
      ∀ x ∈ S.addrs M u, M.mem u' x = V x)
    (hrun : Core.Run.N (M.step c) (M.inD D) n u0 sf) :
    ∃ uE, S.Exit M I w0 uE ∧ Core.Steps (M.step c) (M.inD D) u0 uE ∧
      (∃ m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m uE sf) ∧
      (∀ x, ¬ (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → ¬ S.WZ I w0 x →
        M.mem uE x = M.mem u0 x) ∧
      ∀ x, (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → M.mem uE x = V x := by
  have hS := spec_ok hI hdec hck hcc hv w0 N h0
  have hwz := visit_wz hv
  exact (S.toSide M I dec c D w0 N).level_sound hS hN (fun _ _ _ _ hs => hs.2.1)
    (fun k u hi x hx hw => hS.notZ k u hi x hx (zoneR_mono hwz.1 hwz.2.1 hwz.2.2 hw)) V h0 hval hrun


/-- `spec_level` with `visitOk` decided by its own (sound) decider. -/
theorem spec_level2 (hI : Sym M I) (hdec : DecSound dec) {dec2 : Path → Tm → Option Bool} (hdec2 : DecSound dec2) {c : Img} {D : DomT} {outT lenT : Tm}
    {lim : Nat} (hck : S.check I dec c D = true) (hcc : CallsOk M I.ra (S.cfg I c D))
    (hv : S.visitOk I dec2 outT lenT lim = true)
    (w0 : Nat → Word) {N : Nat} (hN : 0 < N) {u0 sf : M.S} {n : Nat} (h0 : S.Inv M I w0 N 0 u0)
    (V : Word → Byte)
    (hval : ∀ k u u', S.Inv M I w0 N k u → (S.toSide M I dec c D w0 N).Seg k u u' →
      (∀ y, ¬ (y - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → ¬ S.WZ I w0 y →
        M.mem u y = M.mem u0 y) →
      ∀ x ∈ S.addrs M u, M.mem u' x = V x)
    (hrun : Core.Run.N (M.step c) (M.inD D) n u0 sf) :
    ∃ uE, S.Exit M I w0 uE ∧ Core.Steps (M.step c) (M.inD D) u0 uE ∧
      (∃ m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m uE sf) ∧
      (∀ x, ¬ (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → ¬ S.WZ I w0 x →
        M.mem uE x = M.mem u0 x) ∧
      ∀ x, (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → M.mem uE x = V x := by
  have hS := spec_ok2 hI hdec hdec2 hck hcc hv w0 N h0
  have hwz := visit_wz hv
  exact (S.toSide M I dec c D w0 N).level_sound hS hN (fun _ _ _ _ hs => hs.2.1)
    (fun k u hi x hx hw => hS.notZ k u hi x hx (zoneR_mono hwz.1 hwz.2.1 hwz.2.2 hw)) V h0 hval hrun

end

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (S : Spec)

/-- **`Spec.check` from its parts**: the static part, the number of explored ends, and each end's
    `endOk` (one theorem per end, so they are checked separately). -/
theorem Spec.check_of_ends {c : Img} {D : DomT} {n : Nat} (hpre : S.pre I = true)
    (hn : (S.runs I dec c D).map List.length = some n)
    (he : ∀ i, i < n → (S.runs I dec c D).bind (fun l => l[i]?.map (S.endOk I dec)) = some true) :
    S.check I dec c D = true := by
  have e : S.check I dec c D = (S.pre I && match S.runs I dec c D with
      | some outs => outs.all fun e => S.endOk I dec e
      | none => false) := rfl
  rw [e, hpre, Bool.true_and]
  cases hr : S.runs I dec c D with
  | none => rw [hr] at hn; cases hn
  | some l =>
    rw [hr] at hn he
    simp only [Option.map_some, Option.some.injEq] at hn
    simp only [List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := he i (hn ▸ hi)
    simp only [Option.bind_some, List.getElem?_eq_getElem hi, Option.map_some,
      Option.some.injEq] at this
    exact this

/-- **`Spec.check` from chunks**: the static part, at most `K·m` ends, and each chunk of `m`
    ends passing `endOk` (one theorem per chunk, checked separately). -/
theorem Spec.check_of_chunks {c : Img} {D : DomT} (K m : Nat) (hm : 0 < m) (hpre : S.pre I = true)
    (hn : (S.runs I dec c D).map (fun l => decide (l.length ≤ K * m)) = some true)
    (he : ∀ j, j < K → (S.runs I dec c D).map (fun l => ((l.drop (j * m)).take m).all
      (S.endOk I dec)) = some true) :
    S.check I dec c D = true := by
  have e : S.check I dec c D = (S.pre I && match S.runs I dec c D with
      | some outs => outs.all fun e => S.endOk I dec e
      | none => false) := rfl
  rw [e, hpre, Bool.true_and]
  cases hr : S.runs I dec c D with
  | none => rw [hr] at hn; cases hn
  | some l =>
    rw [hr] at hn he
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at hn he
    simp only [List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hj : i / m < K := (Nat.div_lt_iff_lt_mul hm).2 (by have := Nat.mul_comm K m; omega)
    have hc := he (i / m) hj
    rw [List.all_eq_true] at hc
    apply hc
    have h1 : i / m * m ≤ i := Nat.div_mul_le_self i m
    have h2 : i - i / m * m < m := by
      have := Nat.mod_lt i hm; have := Nat.div_add_mod i m; rw [Nat.mul_comm] at this; omega
    rw [List.mem_iff_getElem]
    refine ⟨i - i / m * m, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]; congr 1; omega

end

end NoCompiler.Rel.Reorder
