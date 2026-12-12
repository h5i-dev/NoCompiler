import NoCompiler.Rel.Checker.Gen.Sound

/-!
# Runs that exist: the explorer with progress obligations

The relational checker (`checkWith_sound`) speaks of *finished* runs only: a pair of finished
runs is observably equal. A hot patch's fallback needs more: that the patch's run from a given
state exists, i.e. reaches its exit. For loop-free code this is decided by the same exploration,
with one more check per instruction.

An instruction set names, per instruction, conditions under which the machine has a step there
(`need`: an aligned effective address, an aligned jump target, `false` for a trap). `Progress`
says that these conditions, on a represented state, give a step. `exploreP` is `explore` that
also proves each instruction's conditions under the path, and fails on `dead` (no step).

`exploreP_run`: an accepted exploration from a represented state, where every path ends at a
return or an exit address outside the domain (no cut points), gives a finished run of the
machine that ends at a state represented by one of the explored ends. Together with the
checker's soundness this is total equivalence of the two sides (both runs exist and agree).
-/
namespace NoCompiler.Rel.Gen

section
variable {Img DomT : Type} (I : Isa Img DomT) (need : Img → Word → Side → List Tm)

/-- `explore` with progress: at each instruction, the conditions `need` gives must be proved
    true under the path, and no instruction may be `dead`. -/
def exploreP (K : Cfg Img DomT) : Nat → List (Word × Nat) → Side → Path → Option (List (Side × Path))
  | 0, _, _, _ => none
  | fuel + 1, cnt, σ, P =>
    match σ.pc with
    | none => some [(σ, P)]
    | some pc =>
      if K.inDom K.D pc && (need K.c pc σ).all (fun t => K.dec P (norm t) == some true) then
        match I.sym K.c (K.ldf P) pc σ with
        | .stuck => none
        | .dead => none
        | .next σ' => arrive K (exploreP K fuel) cnt σ' P
        | .fork cnd t f =>
          match K.dec P cnd with
          | some true => arrive K (exploreP K fuel) cnt t P
          | some false => arrive K (exploreP K fuel) cnt f P
          | none =>
            let l := litOf cnd
            match arrive K (exploreP K fuel) cnt t ((l.1, l.2) :: P),
                  arrive K (exploreP K fuel) cnt f ((l.1, !l.2) :: P) with
            | some a, some b => if (a ++ b).length ≤ pathCap then some (a ++ b) else none
            | _, _ => none
      else none
end

section
variable {Img DomT : Type} (M : Mach Img DomT)

/-- An instruction set's progress conditions are sound: on a live represented state in the
    domain, where they all hold, the machine has a step. -/
def Progress (I : Isa Img DomT) (need : Img → Word → Side → List Tm) : Prop :=
  ∀ (c : Img) (ρ : Env) (σ : Side) (s : M.S) (p : Word),
    Rep M I.ra ρ σ s → σ.pc = some p → (∀ t ∈ need c p σ, t.B ρ = true) → ∃ s', M.step c s s'

variable {M}

/-- Where an explored path ends: a return, an exit address, or a cut point. -/
def EndOk (K : Cfg Img DomT) (σ : Side) : Prop :=
  σ.pc = none ∨ ∃ p, σ.pc = some p ∧ (K.exits.contains p = true ∨ (K.cuts.lookup p).isSome = true)

/-- Some explored end is reached by steps from `s`. -/
def Reaches (ra : Nat) (K : Cfg Img DomT) (ρ : Env) (outs : List (Side × Path)) (s : M.S) : Prop :=
  ∃ o ∈ outs, o.2.Holds ρ ∧ EndOk K o.1 ∧ ∃ u, Rep M ra ρ o.1 u ∧ Core.Steps (M.step K.c) (M.inD K.D) s u

theorem Reaches.mono {ra : Nat} {K : Cfg Img DomT} {ρ : Env} {outs outs' : List (Side × Path)}
    {s : M.S} (h : Reaches ra K ρ outs s) (hs : ∀ o ∈ outs, o ∈ outs') : Reaches ra K ρ outs' s := by
  obtain ⟨o, ho, hp, he, u, hr, st⟩ := h
  exact ⟨o, hs o ho, hp, he, u, hr, st⟩

theorem arrive_reaches {ra : Nat} {K : Cfg Img DomT} {ρ : Env}
    {k : List (Word × Nat) → Side → Path → Option (List (Side × Path))}
    (hk : ∀ cnt σ P outs, k cnt σ P = some outs → ∀ (s : M.S), Rep M ra ρ σ s → P.Holds ρ →
      σ.pc.isSome → Reaches ra K ρ outs s)
    {cnt : List (Word × Nat)} {σ : Side} {P : Path} {outs : List (Side × Path)}
    (h : arrive K k cnt σ P = some outs) {s : M.S} (hr : Rep M ra ρ σ s) (hP : P.Holds ρ) :
    Reaches ra K ρ outs s := by
  unfold arrive arriveWith at h
  split at h
  · rename_i hp
    cases h; exact ⟨_, List.mem_singleton_self _, hP, Or.inl hp, s, hr, .refl s⟩
  · rename_i p hp
    split at h
    · rename_i hx
      cases h; exact ⟨_, List.mem_singleton_self _, hP, Or.inr ⟨p, hp, Or.inl hx⟩, s, hr, .refl s⟩
    split at h
    · rename_i n hn
      simp only at h; split at h
      · cases h
        exact ⟨_, List.mem_singleton_self _, hP, Or.inr ⟨p, hp, Or.inr (by simp [hn])⟩, s, hr, .refl s⟩
      · exact hk _ _ _ _ h s hr hP (by simp [hp])
    · exact hk _ _ _ _ h s hr hP (by simp [hp])

theorem exploreP_reaches {I : Isa Img DomT} {need : Img → Word → Side → List Tm} (hI : Sym M I)
    (hprog : Progress M I need) (K : Cfg Img DomT) (hK : K.inDom = I.inDom)
    (hdec : DecSound K.dec) (hld : LdSound K.ldf) {ρ : Env} (hra : M.retOk (ρ.w I.ra))
    (hu : ρ.u = M.uf) :
    ∀ fuel cnt σ P outs, exploreP I need K fuel cnt σ P = some outs → ∀ (s : M.S),
      Rep M I.ra ρ σ s → P.Holds ρ → σ.pc.isSome → Reaches I.ra K ρ outs s := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [exploreP] at h
  | succ fuel ih =>
    intro cnt σ P outs h s hr hP hsome
    obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 hsome
    have hspc : M.pc s = pc := by have := hr.1; rw [hpc] at this; exact this
    unfold exploreP at h
    rw [hpc] at h; simp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcond
      obtain ⟨hD, hneed⟩ := hcond
      have hD' : M.inDom K.D pc := (hI.inDom_iff K.D pc).1 (hK ▸ hD)
      have hneed' : ∀ t ∈ need K.c pc σ, t.B ρ = true := fun t ht => by
        have := hdec ρ P (norm t) true (hneed t ht) hP
        rwa [norm_B] at this
      obtain ⟨s', hst⟩ := hprog K.c ρ σ s pc hr hpc hneed'
      have hin : M.inD K.D s := by unfold Mach.inD; rw [hspc]; exact ⟨hD', hr.2.1⟩
      have prepend {ends : List (Side × Path)} (h : Reaches I.ra K ρ ends s') :
          Reaches I.ra K ρ ends s := by
        obtain ⟨o, ho, hp, he, u, hr, st⟩ := h
        exact ⟨o, ho, hp, he, u, hr, .step hin hst st⟩
      have hk := fun cnt σ P outs h s hr hP hs => ih cnt σ P outs h s hr hP hs
      have hcov := hI.sound K.c (K.ldf P) ρ σ s s' pc (fun op m a => hld ρ P op m a hP) hr hpc
        hra hu hst
      revert hcov h
      generalize I.sym K.c (K.ldf P) pc σ = R
      intro h hcov
      cases R with
      | stuck => cases h
      | dead => cases h
      | next σ' => exact prepend (arrive_reaches hk h hcov hP)
      | fork cnd t f =>
        simp only at h
        split at h
        · rename_i hd
          have hb := hdec ρ P cnd true hd hP
          rcases hcov with ⟨_, hc⟩ | ⟨hc, _⟩
          · exact prepend (arrive_reaches hk h hc hP)
          · rw [hb] at hc; cases hc
        · rename_i hd
          have hb := hdec ρ P cnd false hd hP
          rcases hcov with ⟨hc, _⟩ | ⟨_, hc⟩
          · rw [hb] at hc; cases hc
          · exact prepend (arrive_reaches hk h hc hP)
        · split at h
          · rename_i a b ha hb'
            split at h
            case isFalse => cases h
            cases h
            have hl := litOf_B ρ cnd
            rcases hcov with ⟨hc, hrt⟩ | ⟨hc, hrf⟩
            · refine (prepend (arrive_reaches hk ha hrt ?_)).mono
                (fun o ho => List.mem_append_left _ ho)
              intro q hq
              rcases List.mem_cons.1 hq with e | hq
              · subst e; rw [hc] at hl; simp only at hl ⊢
                revert hl; cases (litOf cnd).1.B ρ <;> cases (litOf cnd).2 <;> simp
              · exact hP q hq
            · refine (prepend (arrive_reaches hk hb' hrf ?_)).mono
                (fun o ho => List.mem_append_right _ ho)
              intro q hq
              rcases List.mem_cons.1 hq with e | hq
              · subst e; rw [hc] at hl; simp only at hl ⊢
                revert hl; cases (litOf cnd).1.B ρ <;> cases (litOf cnd).2 <;> simp
              · exact hP q hq
          · cases h
    · cases h

theorem steps_run {σ : Type} {step : σ → σ → Prop} {inD : σ → Prop} {s u : σ}
    (h : Core.Steps step inD s u) (hu : ¬ inD u) : Core.Run step inD s u := by
  induction h with
  | refl => exact .done hu
  | step hd hs _ ih => exact .step hd hs (ih hu)

/-- **A run exists.** An accepted `exploreP` without cut points, whose exit addresses lie
    outside the domain, from a represented state whose return address lies outside the domain:
    the machine has a finished run from it, ending at a state represented by an explored end. -/
theorem exploreP_run {I : Isa Img DomT} {need : Img → Word → Side → List Tm} (hI : Sym M I)
    (hprog : Progress M I need) (K : Cfg Img DomT) (hK : K.inDom = I.inDom)
    (hdec : DecSound K.dec) (hld : LdSound K.ldf) {ρ : Env} (hra : M.retOk (ρ.w I.ra))
    (hu : ρ.u = M.uf) (hcuts : K.cuts = [])
    (hexits : K.exits.all (fun p => !K.inDom K.D p) = true)
    (hret : ¬ M.inDom K.D (M.retPc (ρ.w I.ra)))
    {fuel : Nat} {σ : Side} {P : Path} {outs : List (Side × Path)}
    (h : exploreP I need K fuel [] σ P = some outs) {s : M.S} (hr : Rep M I.ra ρ σ s)
    (hP : P.Holds ρ) (hsome : σ.pc.isSome) :
    ∃ o ∈ outs, o.2.Holds ρ ∧ ∃ u, Rep M I.ra ρ o.1 u ∧ Core.Run (M.step K.c) (M.inD K.D) s u := by
  obtain ⟨o, ho, hp, he, u, hru, st⟩ :=
    exploreP_reaches hI hprog K hK hdec hld hra hu fuel [] σ P outs h s hr hP hsome
  refine ⟨o, ho, hp, u, hru, steps_run st ?_⟩
  unfold Mach.inD
  rcases he with hn | ⟨p, hp', hx | hc⟩
  · have := hru.1; rw [hn] at this; rw [this]; exact fun h => hret h.1
  · have := hru.1; rw [hp'] at this; rw [this]
    have hout := List.all_eq_true.1 hexits p (List.contains_iff_mem.mp hx)
    simp only [Bool.not_eq_true'] at hout
    intro h
    have hin := (hI.inDom_iff K.D p).2 h.1
    rw [← hK, hout] at hin
    cases hin
  · rw [hcuts] at hc; simp at hc

end

end NoCompiler.Rel.Gen
