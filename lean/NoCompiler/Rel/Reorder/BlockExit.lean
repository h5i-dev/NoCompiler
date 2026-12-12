import NoCompiler.Rel.Reorder.Block

/-!
# A reorder block as one step of the general checker: the exit link

At the nests' exits the two sides hold their specs' exit cuts (over the block variables `w0`, each
with its own valuation), their memories agree outside the zone, and each keeps its frame words.
`exitCut` is the general checker's cut there: the exit cuts' terms renamed (block variables to
their terms, each side's cut variables shifted), the left memory a fresh memory variable with the
kept words and the exit cut's slots on it, the right memory the same with the zone's words (fresh
variables) under the right side's kept words and slots. `exit_holds`: it holds at the exits under a
valuation that extends the block's start valuation.
-/

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Machine

/-- Words over the entry variables and `vs` (no memory, no segment-start registers). -/
def Tm.wordsIn (vs : List Nat) : Tm → Bool
  | .var i => decide (i < 32) || vs.contains i
  | .lit _ | .blit _ => true
  | .rop _ a b | .rwop _ a b | .br _ a b => Tm.wordsIn vs a && Tm.wordsIn vs b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => Tm.wordsIn vs a
  | .ite c a b | .uf _ c a b => Tm.wordsIn vs c && Tm.wordsIn vs a && Tm.wordsIn vs b
  | .hv .. | .mvar _ | .ld .. | .st .. => false

theorem wordsIn_eval {vs : List Nat} {ρ ρ' : Env} (hw : ∀ i, (i < 32 ∨ i ∈ vs) → ρ.w i = ρ'.w i)
    (hu : ρ.u = ρ'.u) : ∀ t : Tm, Tm.wordsIn vs t = true → t.eval ρ = t.eval ρ' := by
  intro t ht
  induction t with
  | var i =>
    simp only [Tm.wordsIn, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ht
    simp [Tm.eval, hw i ht]
  | lit | blit => rfl
  | hv | mvar | ld | st => simp [Tm.wordsIn] at ht
  | uf k a b c iha ihb ihc =>
    simp only [Tm.wordsIn, Bool.and_eq_true] at ht
    simp only [Tm.eval, iha ht.1.1, ihb ht.1.2, ihc ht.2, hu]
  | _ => simp_all [Tm.wordsIn, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

theorem lookup_mem {bind : List (Nat × Tm)} {i : Nat} {t : Tm} (h : bind.lookup i = some t) :
    (i, t) ∈ bind := by
  induction bind with
  | nil => cases h
  | cons p r ih =>
    obtain ⟨j, s⟩ := p
    simp only [List.lookup] at h
    by_cases e : i = j
    · subst e; simp at h; subst h; exact List.mem_cons_self ..
    · have : (i == j) = false := by simpa using e
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The bound terms agree where the entry variables and the block's fresh variables do. -/
theorem bindT_W {bind : List (Nat × Tm)} (hb : ∀ b ∈ bind, Tm.pure 32 b.2 = true) {ρ ρ' : Env}
    (hw : ∀ i, i < 32 → ρ.w i = ρ'.w i) (hv : ∀ i, i < 32 → ρ.w (blockVar + i) = ρ'.w (blockVar + i))
    {i : Nat} (hi : i < 32) : (bindT bind i).W ρ = (bindT bind i).W ρ' := by
  unfold bindT
  split
  · rename_i t ht
    split
    · exact pure_W hw (hb _ (lookup_mem ht))
    · exact hv i hi
  · exact hv i hi

section
variable {Img DomT : Type} (I : Isa Img DomT)

/-- The zone's words' first address. -/
def Block.zLo (B : Block) (ra sp : Nat) : Tm :=
  .rop .sub (B.spT ra sp) (.lit (BitVec.ofNat 64 B.R.left.zone))

/-- The zone's words. -/
def Block.nZ (B : Block) : Nat := (B.R.left.zone + B.R.left.zoneHi) / 8

/-- The general checker's cut at the nests' exits. -/
def Block.exitCut (B : Block) (ra sp : Nat) (EL ER : Cut) : Cut :=
  let θL := renθ ra B.bind EL.vars B.offXL
  let θR := renθ ra B.bind ER.vars B.offXR
  { pcL := EL.pcL, pcR := ER.pcL,
    vars := EL.vars.map (· + B.offXL) ++ ER.vars.map (· + B.offXR) ++
      (List.range B.nZ).map (B.zv + ·),
    mem := B.mX,
    regsL := EL.regsL.map fun q => (q.1, rn θL q.2),
    regsR := ER.regsL.map fun q => (q.1, rn θR q.2),
    slotsL := B.keepL.map (fun k => (k.1, 8, k.2)) ++ EL.slotsL.map (rnSlot θL),
    slotsR := B.keepR.map (fun k => (k.1, 8, k.2)) ++ ER.slotsL.map (rnSlot θR) ++
      zW (B.zLo ra sp) B.zv B.nZ,
    facts := EL.facts.map (rn θL) ++ ER.facts.map (rn θR) }

/-- An exit cut's terms are words over its variables. -/
def exitTermsOk (E : Cut) : Bool :=
  !E.retL && E.regsL.all (fun q => Tm.wordsIn E.vars q.2) &&
    E.slotsL.all (fun s => Tm.wordsIn E.vars s.1 && Tm.wordsIn E.vars s.2.2) &&
    E.facts.all (Tm.wordsIn E.vars)

/-- The exit cut's checks: the exit cuts' terms, the zone in words, the variables apart. -/
def Block.exitOk (B : Block) (ra sp : Nat) (EL ER : Cut) : Bool :=
  let A := EL.vars.map (· + B.offXL)
  let Bv := ER.vars.map (· + B.offXR)
  exitTermsOk EL && exitTermsOk ER && ra != sp &&
    (B.R.left.zone + B.R.left.zoneHi) % 8 == 0 && decide (B.R.left.zone + B.R.left.zoneHi < 2 ^ 64) &&
    (A ++ Bv).all (fun v => decide (32 ≤ v) && decide (v < blockVar)) &&
    A.all (fun v => !Bv.contains v) && decide (blockVar + 32 ≤ B.zv)

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT}

theorem exitTermsOk_parts {E : Cut} (h : exitTermsOk E = true) :
    E.retL = false ∧ (∀ q ∈ E.regsL, Tm.wordsIn E.vars q.2 = true) ∧
      (∀ s ∈ E.slotsL, Tm.wordsIn E.vars s.1 = true ∧ Tm.wordsIn E.vars s.2.2 = true) ∧
      ∀ f ∈ E.facts, Tm.wordsIn E.vars f = true := by
  simp only [exitTermsOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- An exit cut's renamed terms under the extended valuation are its terms under its own. -/
theorem exit_rn {ra : Nat} {bind : List (Nat × Tm)} {E : Cut} {off : Nat} {ρ5 ρE : Env}
    (hwE : ∀ i, i < 32 → blockW ra bind ρ5 i = ρE.w i) (hvE : ∀ v ∈ E.vars, ρ5.w (v + off) = ρE.w v)
    (hu : ρ5.u = ρE.u) {t : Tm} (ht : Tm.wordsIn E.vars t = true) :
    (rn (renθ ra bind E.vars off) t).eval ρ5 = t.eval ρE := by
  rw [rn_eval renθ_isWT]
  refine wordsIn_eval (ρ := ρ5.cutUsing (renθ ra bind E.vars off) fun _ => none)
    (fun i hi => ?_) hu t ht
  by_cases h32 : i < 32
  · rw [renθ_w ρ5 h32]; exact hwE i h32
  · have hiv : i ∈ E.vars := hi.resolve_left h32
    simp [Env.cutUsing, renθ, h32, hiv, hvE i hiv]

/-- **The exit link**: the general checker's exit cut holds at the exits, under a valuation that
    is the block's start valuation `ρ4` but for the exit cut's own variables and memory. -/
theorem exit_holds (hI : Sym M I) {B : Block} {EL ER : Cut} (hck : B.exitOk I.ra I.sp EL ER = true)
    (hb : ∀ b ∈ B.bind, Tm.pure 32 b.2 = true)
    (hkp : ∀ k ∈ B.keepL ++ B.keepR, Tm.pure 32 k.1 = true ∧ Tm.pure 32 k.2 = true)
    {ρ4 : Env} {uE vE : M.S} (hu4 : ρ4.u = M.uf)
    (hEL : ∃ ρ : Env, CutHolds (M := M) I.ra EL ρ (ρ.w I.ra) uE uE ∧ ρ.u = M.uf ∧
      ∀ i, i < 32 → ρ.w i = blockW I.ra B.bind ρ4 i)
    (hER : ∃ ρ : Env, CutHolds (M := M) I.ra ER ρ (ρ.w I.ra) vE vE ∧ ρ.u = M.uf ∧
      ∀ i, i < 32 → ρ.w i = blockW I.ra B.bind ρ4 i)
    (hrel : ∀ x, ¬ (zoneR (blockW I.ra B.bind ρ4 I.sp) B.R.left.zone B.R.left.zoneHi).mem x →
      M.mem uE x = M.mem vE x)
    (hkL : ∀ k ∈ B.keepL, writeLE (M.mem uE) (k.1.W ρ4) (k.2.W ρ4).toNat 8 = M.mem uE)
    (hkR : ∀ k ∈ B.keepR, writeLE (M.mem vE) (k.1.W ρ4) (k.2.W ρ4).toNat 8 = M.mem vE) :
    ∃ ρ5 : Env, CutHolds (M := M) I.ra (B.exitCut I.ra I.sp EL ER) ρ5 (ρ5.w I.ra) uE vE ∧
      (∀ i, i < 32 → ρ5.w i = ρ4.w i) ∧ ρ5.u = ρ4.u ∧ (∀ j, j ≠ B.mX → ρ5.m j = ρ4.m j) := by
  obtain ⟨ρL, hcL, huL, hwL⟩ := hEL
  obtain ⟨ρR, hcR, huR, hwR⟩ := hER
  unfold Block.exitOk at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', List.contains_iff_mem] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨htL, htR⟩, hrasp⟩, h8⟩, hz64⟩, hvs⟩, hAB⟩, hzv⟩ := hck
  obtain ⟨hrlL, hrgL, hslL, hfL⟩ := exitTermsOk_parts htL
  obtain ⟨hrlR, hrgR, hslR, hfR⟩ := exitTermsOk_parts htR
  let A := EL.vars.map (· + B.offXL)
  let Bv := ER.vars.map (· + B.offXR)
  let lo := (B.zLo I.ra I.sp).W ρ4
  let ρ5 : Env := { ρ4 with
    w := fun v => if v ∈ A then ρL.w (v - B.offXL) else if v ∈ Bv then ρR.w (v - B.offXR)
      else if B.zv ≤ v ∧ v < B.zv + B.nZ then
        BitVec.ofNat 64 (readLE (M.mem vE) (lo + BitVec.ofNat 64 (8 * (v - B.zv))) 8)
      else ρ4.w v
    m := fun j => if j = B.mX then M.mem uE else ρ4.m j }
  have hA : ∀ v ∈ A ++ Bv, 32 ≤ v ∧ v < blockVar := fun v hv => by
    have := hvs v hv; exact ⟨this.1, this.2⟩
  have notAB : ∀ v, (v < 32 ∨ (blockVar ≤ v ∧ v < blockVar + 32)) → v ∉ A ∧ v ∉ Bv := by
    intro v hv
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have := hA v (List.mem_append_left _ hm); omega
    · have := hA v (List.mem_append_right _ hm); omega
  have h5w : ∀ v, (v < 32 ∨ (blockVar ≤ v ∧ v < blockVar + 32)) → ρ5.w v = ρ4.w v := by
    intro v hv
    obtain ⟨n1, n2⟩ := notAB v hv
    have n3 : ¬ (B.zv ≤ v ∧ v < B.zv + B.nZ) := by omega
    simp only [ρ5, n1, n2, n3, if_false]
  have h32 : ∀ i, i < 32 → ρ5.w i = ρ4.w i := fun i hi => h5w i (Or.inl hi)
  have hbw : ∀ i, i < 32 → blockW I.ra B.bind ρ5 i = blockW I.ra B.bind ρ4 i := by
    intro i hi
    unfold blockW
    split
    · exact h32 i hi
    · exact bindT_W hb h32 (fun j hj => h5w _ (Or.inr ⟨by omega, by omega⟩)) hi
  have hpure : ∀ t, Tm.pure 32 t = true → t.W ρ5 = t.W ρ4 := fun t ht => pure_W h32 ht
  have hspT : (B.spT I.ra I.sp).W ρ5 = blockW I.ra B.bind ρ4 I.sp := by
    unfold Block.spT
    simp only [renθ, hI.sp_lt, if_true, show I.sp ≠ I.ra from fun e => hrasp e.symm, if_false,
      Option.getD_some]
    rw [← hbw _ hI.sp_lt]; unfold blockW; rw [if_neg (fun e => hrasp e.symm)]
  have hspT4 : (B.spT I.ra I.sp).W ρ4 = blockW I.ra B.bind ρ4 I.sp := by
    rw [← hspT]
    unfold Block.spT
    simp only [renθ, hI.sp_lt, if_true, show I.sp ≠ I.ra from fun e => hrasp e.symm, if_false,
      Option.getD_some]
    exact bindT_W hb (fun i hi => (h32 i hi).symm)
      (fun j hj => (h5w _ (Or.inr ⟨by omega, by omega⟩)).symm) hI.sp_lt
  -- the exit cuts' terms
  have hvL : ∀ v ∈ EL.vars, ρ5.w (v + B.offXL) = ρL.w v := fun v hv => by
    have hm : v + B.offXL ∈ A := List.mem_map.2 ⟨v, hv, rfl⟩
    simp only [ρ5, hm, if_true, Nat.add_sub_cancel]
  have hvR : ∀ v ∈ ER.vars, ρ5.w (v + B.offXR) = ρR.w v := fun v hv => by
    have hm : v + B.offXR ∈ Bv := List.mem_map.2 ⟨v, hv, rfl⟩
    have hn : v + B.offXR ∉ A := fun h => by
      have := hAB _ h; rw [List.contains_iff_mem.2 hm] at this; cases this
    simp only [ρ5, hm, hn, if_true, if_false, Nat.add_sub_cancel]
  have hu5 : ρ5.u = M.uf := hu4
  have hEw : ∀ ρE : Env, (∀ i, i < 32 → ρE.w i = blockW I.ra B.bind ρ4 i) →
      ∀ i, i < 32 → blockW I.ra B.bind ρ5 i = ρE.w i := fun ρE h i hi => by
    rw [hbw i hi, h i hi]
  have rnL : ∀ t, Tm.wordsIn EL.vars t = true →
      (rn (renθ I.ra B.bind EL.vars B.offXL) t).eval ρ5 = t.eval ρL :=
    fun t ht => exit_rn (hEw ρL hwL) hvL (hu5.trans huL.symm) ht
  have rnR : ∀ t, Tm.wordsIn ER.vars t = true →
      (rn (renθ I.ra B.bind ER.vars B.offXR) t).eval ρ5 = t.eval ρR :=
    fun t ht => exit_rn (hEw ρR hwR) hvR (hu5.trans huR.symm) ht
  obtain ⟨hpL, -, hxL, -, hxiL, -, hrL, -, hmL, -, hfsL⟩ := hcL
  obtain ⟨hpR, -, hxR, -, hxiR, -, hrR, -, hmR, -, hfsR⟩ := hcR
  have hpL' : M.pc uE = EL.pcL := by simpa [Cut.pcLo, hrlL] using hpL
  have hpR' : M.pc vE = ER.pcL := by simpa [Cut.pcLo, hrlR] using hpR
  have hmX : ρ5.m B.mX = M.mem uE := by simp [ρ5]
  -- a memory's own slots again
  have idem : ∀ (E : Cut) (ρE : Env) (off : Nat) (u : M.S),
      (∀ s ∈ E.slotsL, Tm.wordsIn E.vars s.1 = true ∧ Tm.wordsIn E.vars s.2.2 = true) →
      (∀ t, Tm.wordsIn E.vars t = true → (rn (renθ I.ra B.bind E.vars off) t).eval ρ5 = t.eval ρE) →
      M.mem u = E.memL.M ρE →
      stM ρ5 (E.slotsL.map (rnSlot (renθ I.ra B.bind E.vars off))) (M.mem u) = M.mem u := by
    intro E ρE off u hsl hrn hm
    have hmap := stM_map (ρ := ρE) (ρ' := ρ5) (m := M.mem u)
      (f := rnSlot (renθ I.ra B.bind E.vars off)) E.slotsL fun s hs =>
        ⟨(by show (rn _ s.1).W ρ5 = _; unfold Tm.W; rw [hrn _ (hsl s hs).1]), rfl,
          (by show (rn _ s.2.2).W ρ5 = _; unfold Tm.W; rw [hrn _ (hsl s hs).2])⟩
    rw [hmap]
    have e : M.mem u = stM ρE E.slotsL (ρE.m E.mem) := by rw [hm]; exact cutMem_M ρE E.mem E.slotsL
    have h2 := stM_idem ρE E.slotsL (ρE.m E.mem)
    rw [← e] at h2
    exact h2
  have keepSame : ∀ (ks : List (Tm × Tm)) (u : M.S),
      (∀ k ∈ ks, Tm.pure 32 k.1 = true ∧ Tm.pure 32 k.2 = true) →
      (∀ k ∈ ks, writeLE (M.mem u) (k.1.W ρ4) (k.2.W ρ4).toNat 8 = M.mem u) →
      stM ρ5 (ks.map fun k => (k.1, 8, k.2)) (M.mem u) = M.mem u := by
    intro ks u hp hk
    apply stM_same
    intro s hs
    obtain ⟨k, hkm, rfl⟩ := List.mem_map.1 hs
    show writeLE _ (k.1.W ρ5) (k.2.W ρ5).toNat 8 = _
    rw [hpure _ (hp k hkm).1, hpure _ (hp k hkm).2]; exact hk k hkm
  have hzLo : (B.zLo I.ra I.sp).W ρ5 = lo := by
    show (B.spT I.ra I.sp).W ρ5 - _ = (B.spT I.ra I.sp).W ρ4 - _
    rw [hspT, hspT4]; rfl
  have zone : stM ρ5 (zW (B.zLo I.ra I.sp) B.zv B.nZ) (M.mem uE) = M.mem vE := by
    funext x
    have hn8 : 8 * B.nZ = B.R.left.zone + B.R.left.zoneHi := by unfold Block.nZ; omega
    rw [zW_stM (n0 := B.nZ) (tm := M.mem vE) (fun i hi => ?_) B.nZ (Nat.le_refl _) (by omega)]
    · split
      · rfl
      · rename_i hx
        refine hrel x fun hz => hx ?_
        unfold zoneR Machine.Region.mem at hz
        rw [hn8, hzLo]
        show (x - lo).toNat < _
        have : lo = blockW I.ra B.bind ρ4 I.sp - BitVec.ofNat 64 B.R.left.zone := by
          show (B.spT I.ra I.sp).W ρ4 - _ = _; rw [hspT4]; rfl
        rw [this]; exact hz
    · have n1 : B.zv + i ∉ A := fun h => by
        have := (hA _ (List.mem_append_left _ h)).2; omega
      have n2 : B.zv + i ∉ Bv := fun h => by
        have := (hA _ (List.mem_append_right _ h)).2; omega
      have n3 : B.zv ≤ B.zv + i ∧ B.zv + i < B.zv + B.nZ := ⟨by omega, by omega⟩
      simp only [ρ5, n1, n2, n3, if_false, if_true, and_self, Nat.add_sub_cancel_left, hzLo]
  refine ⟨ρ5, ⟨?_, ?_, hxL, hxR, hxiL, hxiR, ?_, ?_, ?_, ?_, ?_⟩, h32, rfl,
    fun j hj => by simp [ρ5, hj]⟩
  · show M.pc uE = EL.pcL; exact hpL'
  · show M.pc vE = ER.pcL; exact hpR'
  · intro q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
    show M.reg uE q0.1.val = (rn _ q0.2).W ρ5
    rw [hrL q0 hq0]; unfold Tm.W; rw [rnL _ (hrgL q0 hq0)]
  · intro q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
    show M.reg vE q0.1.val = (rn _ q0.2).W ρ5
    rw [hrR q0 hq0]; unfold Tm.W; rw [rnR _ (hrgR q0 hq0)]
  · show M.mem uE = (cutMem (B.keepL.map (fun k => (k.1, 8, k.2)) ++
      EL.slotsL.map (rnSlot (renθ I.ra B.bind EL.vars B.offXL))) B.mX).M ρ5
    rw [cutMem_M, hmX, stM_append, idem EL ρL B.offXL uE hslL rnL hmL,
      keepSame B.keepL uE (fun k hk => hkp k (List.mem_append_left _ hk)) hkL]
  · show M.mem vE = (cutMem (B.keepR.map (fun k => (k.1, 8, k.2)) ++
      ER.slotsL.map (rnSlot (renθ I.ra B.bind ER.vars B.offXR)) ++
      zW (B.zLo I.ra I.sp) B.zv B.nZ) B.mX).M ρ5
    rw [cutMem_M, hmX, stM_append, stM_append, zone, idem ER ρR B.offXR vE hslR rnR hmR,
      keepSame B.keepR vE (fun k hk => hkp k (List.mem_append_right _ hk)) hkR]
  · intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
      unfold Tm.B; rw [rnL _ (hfL f0 hf0)]; exact hfsL f0 hf0
    · obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
      unfold Tm.B; rw [rnR _ (hfR f0 hf0)]; exact hfsR f0 hf0

end

end NoCompiler.Rel.Reorder
