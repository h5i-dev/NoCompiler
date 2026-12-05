import NoCompiler.Rel.Point
import NoCompiler.Rel.Walk
import NoCompiler.Typed.Sound.Prog

/-
The type checker's call-site guarantee, exported (review 11ea12de point 3).

`Fn.check_sound` concludes only `Meets` (every run from an admitted entry stays in the function and
ends in `Done`). The callee's precondition at each `jal ra` is proved inside that proof (the call
rule, `Fn.callAt_step` → `Fn.callee_pre`) but not exported. This file adds the export without
changing the checker or the existing proof:

* `CallsAt c e G D u`: if `u` (inside `D`, live) is a `jal ra` into `e`, the entry state satisfies
  `G`. `CallObsFrom`: this at every state a run from `s` reaches inside `D`.
* `MeetsO` = `Meets` ∧ `CallObsFrom` from every admitted entry.
* `Fn.check_soundO`: a function the checker accepts, whose callees meet `MeetsO`, meets `MeetsO`.
  The proof reuses the per-instruction part of the soundness proof (`Fn.runStep`) with one more
  `Runner` (`Runner.obs`, as `Rel/Point.lean`'s `Runner.points` does for leaves). At a point of
  the function, the observation comes from the point's type (`Fn.callsAt_of_inv`, the first half
  of the call rule); inside a callee, from the callee's `MeetsO`.
* `Prog.check_soundO`: Theorem D with `MeetsO` (same induction as `Prog.check_sound`).
* `calls_of_main`: for a `main` that never returns (`post = false`), every state of the
  whole-program run (`Walk.Reach`, any environment) at a `jal ra, e` enters `e` with `G`.

Proved once for the original program; the walker's `box` takes it for every candidate `B′`.
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

section defs
variable (c : Code) (e : Word) (G : State → Prop)

/-- At a live `jal ra` into `e` inside `D`, the entry state satisfies `G`. -/
def CallsAt (D : Dom) (u : State) : Prop :=
  D.mem u.pc → u.exit = none → ∀ (off : BitVec 21) (u₁ : State), c.instr u.pc = some (.jal 1 off) →
    NoCompiler.exec (.jal 1 off) u = some u₁ → u₁.pc = e → G u₁

/-- Every state reached from `s` inside `D`. -/
def CallObsFrom (D : Dom) (s : State) : Prop := ∀ u, Steps c D s u → CallsAt c e G D u

/-- Every state after at least one step from `s`. -/
def ObsAfter (D : Dom) (s : State) : Prop :=
  ∀ u₁ u, D.mem s.pc → Step c Perm.top s u₁ → Steps c D u₁ u → CallsAt c e G D u

/-- `Meets`, and the call observation on every run from an admitted entry. -/
def MeetsO (D : Dom) (entry : Word) (T : TokEnv) (σ : Sig) : Prop :=
  Meets c D entry T σ ∧ ∀ a s, Entry D entry s → (σ.spec T).pre a s → CallObsFrom c e G D s
end defs

section lemmas
variable {c : Code} {e : Word} {G : State → Prop}

theorem callsAt_final {D : Dom} {s : State} (h : Final D s) : CallsAt c e G D s := by
  intro hd hx
  rcases h with h | h
  · exact absurd hd h
  · exact absurd hx h

theorem obsAfter_final {D : Dom} {s : State} (h : Final D s) : ObsAfter c e G D s := by
  intro u₁ u hd hst _
  rcases h with h | h
  · exact absurd hd h
  · cases hst <;> contradiction

theorem step_det_top {s s₁ u₁ : State} {i : Instr} (hi : c.instr s.pc = some i)
    (hx : NoCompiler.exec i s = some s₁) (hst : Step c Perm.top s u₁) : u₁ = s₁ := by
  cases hst with
  | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; rw [hx] at hx'; cases hx'; rfl
  | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; rw [exec_ecall] at hx; cases hx

theorem obsAfter_exec {D : Dom} {s s₁ : State} {i : Instr} (hi : c.instr s.pc = some i)
    (hx : NoCompiler.exec i s = some s₁) (hn : CallsAt c e G D s₁ ∧ ObsAfter c e G D s₁) :
    ObsAfter c e G D s := by
  intro u₁ u _ hst hs
  cases step_det_top hi hx hst
  cases hs with
  | refl => exact hn.1
  | step hd' hst' hs' => exact hn.2 _ _ hd' hst' hs'

theorem obsAfter_sys {D : Dom} {s : State} (hi : c.instr s.pc = some .ecall)
    (hn : ∀ s', Sys s s' → CallsAt c e G D s' ∧ ObsAfter c e G D s') : ObsAfter c e G D s := by
  intro u₁ u _ hst hs
  cases hst with
  | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; rw [exec_ecall] at hx'; cases hx'
  | sys _ _ _ hsy =>
    have h := hn _ hsy
    cases hs with
    | refl => exact h.1
    | step hd' hst' hs' => exact h.2 _ _ hd' hst' hs'

/-- A run inside `D` from a state whose runs inside `Dg` reach `Q`: it is still inside `Dg`, or it
    passed a state satisfying `Q`. -/
theorem steps_split {P : Perm} {Dg D : Dom} {Q : State → Prop} {s u : State}
    (h : Reach c P Dg Q s) (hs : Steps c D s u) :
    (Steps c Dg s u ∧ Dg.mem u.pc) ∨ ∃ m, Q m ∧ Steps c D m u := by
  revert h
  induction hs with
  | refl x =>
    intro h
    cases h with
    | done hq => exact .inr ⟨x, hq, .refl x⟩
    | step hd _ _ => exact .inl ⟨.refl x, hd⟩
  | @step x x₁ y hd hst rest ih =>
    intro h
    cases h with
    | done hq => exact .inr ⟨x, hq, .step hd hst rest⟩
    | step hdg hex hall =>
      obtain ⟨_, h₁⟩ := hex
      rcases ih (hall _ (h₁.restrict hst)) with ⟨hs', hm⟩ | r
      · exact .inl ⟨.step hdg hst hs', hm⟩
      · exact .inr r

/-- The callee judgment of `Runner.obs`: verified, and observed on its own region. -/
def CalleeO (c : Code) (e : Word) (G : State → Prop) {α : Type} (Dg : Dom) (entry : Word)
    (sp : Spec α) : Prop :=
  VerifiedImg c Dg entry sp ∧ ∀ a s, Entry Dg entry s → sp.pre a s → CallObsFrom c e G Dg s

theorem obsAfter_call {D Dg : Dom} {α : Type} {entry : Word} {sp : Spec α} {s s₁ : State}
    {i : Instr} (hi : c.instr s.pc = some i) (hs : NoCompiler.exec i s = some s₁)
    (hg : CalleeO c e G Dg entry sp) (a : α) (he : Entry Dg entry s₁) (hpre : sp.pre a s₁)
    (k : ∀ s', sp.Done a s₁ s' → (∀ x, ¬ (sp.perm a s₁).writable x → s'.mem x = s₁.mem x) →
      CallsAt c e G D s' ∧ ObsAfter c e G D s') :
    ObsAfter c e G D s := by
  intro u₁ u _ hst hsteps
  cases step_det_top hi hs hst
  rcases steps_split (hg.1.frame a _ he hpre) hsteps with ⟨hs', hdg⟩ | ⟨m, ⟨_, hdn, hfr⟩, hm⟩
  · exact fun _ hx => hg.2 a _ he hpre u hs' hdg hx
  · obtain ⟨c1, o1⟩ := k m hdn hfr
    cases hm with
    | refl => exact c1
    | step hd' hst' hs'' => exact o1 _ _ hd' hst' hs''

/-- The runner whose judgment is `ObsAfter`; callees are `CalleeO`. -/
def Runner.obs {P : Perm} {D : Dom} {Q : State → Prop} (hQ : ∀ s, Q s → Final D s) :
    Runner c P D Q where
  R := ObsAfter c e G D
  next := fun s => CallsAt c e G D s ∧ ObsAfter c e G D s
  later := fun s => CallsAt c e G D s ∧ ObsAfter c e G D s
  callee := fun Dg entry sp => CalleeO c e G Dg entry sp
  later_next := fun _ h => h
  done := fun _ hq => obsAfter_final (hQ _ hq)
  done_later := fun _ hq => ⟨callsAt_final (hQ _ hq), obsAfter_final (hQ _ hq)⟩
  exec := fun _ _ hi _ hx hn => obsAfter_exec hi hx hn
  sys := fun _ _ hi _ _ hn => obsAfter_sys hi hn
  call := fun _ _ hi _ hs hg a he hpre _ _ k => obsAfter_call hi hs hg a he hpre k

end lemmas

/-! ## The call rule's first half: the callee's precondition at a `jal ra` -/

section callpre
variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val}

/-- At a point whose type admits `jal ra, off` (`callOk`), the state after the jump satisfies the
    callee's precondition and has an aligned sp (as in `Fn.callAt_step`). -/
theorem Fn.callOk_pre (hst : f.StructSpec) {S : STy} {s : State} {ι : Val} {Ft : TokFp}
    {k : Nat} {off : BitVec 21} (hI : Inv f T P s0 ι0 S s ι Ft) (hk : f.callOk k S off = true) :
    ∃ g, (f.pcOf k + off.signExtend 64, g) ∈ f.callees ∧ ∃ a,
      (g.spec T).pre a ((s.setReg 1 (s.pc + 4)).setPc (f.pcOf k + off.signExtend 64)) ∧
      aligned (((s.setReg 1 (s.pc + 4)).setPc (f.pcOf k + off.signExtend 64)).reg Reg.sp) 16 := by
  unfold Fn.callOk at hk
  generalize f.pcOf k + off.signExtend 64 = t at hk ⊢
  unfold Fn.callAt at hk
  cases hg : f.callees.lookup t with
  | none => rw [hg] at hk; cases hk
  | some g =>
  rw [hg] at hk
  simp only at hk
  cases hθ : Fn.callInst S g with
  | none => rw [hθ] at hk; cases hk
  | some θ =>
  rw [hθ] at hk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨hin, hpre⟩, hstk⟩, hk⟩ := hk
  cases hls : Fn.lends S g θ with
  | none => rw [hls] at hk; cases hk
  | some ls =>
  rw [hls] at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨hap, -⟩, -⟩, -⟩, -⟩ := hk
  have hgm := lookup_mem hg
  have hok := Fn.calleeOk_spec (hst.callees _ hgm)
  have hregs1 : ∀ r : Reg, r ≠ 1 → ((s.setReg 1 (s.pc + 4)).setPc t).reg r = s.reg r := by
    intro r hr; simp [State.reg_setReg_other _ _ _ _ hr]
  have hmem1 : ((s.setReg 1 (s.pc + 4)).setPc t).mem = s.mem := by simp
  obtain ⟨hpre', -⟩ := f.callee_pre hst hI hok
    (fun p hp => by have := hin p hp; revert this; cases S.reg p.1 <;> simp) hpre hstk hls hap _
    hregs1 hmem1
  have hspn := hI.sp_toNat hst
  refine ⟨g, hgm, _, hpre', ?_⟩
  unfold aligned
  rw [hregs1 2 (by decide), hspn.1]
  have := hI.spAl; have := hspn.2.2; have := hspn.2.1; have := hI.stackLe
  omega

variable {e : Word} {G : State → Prop}

/-- At a point of a checked function, its type gives the observation. -/
theorem Fn.callsAt_of_inv (hst : f.StructSpec) {c : Code}
    (hinstr : ∀ k < f.size, f.instr c k = true) {D : Dom} {k : Nat} {S : STy} {s : State}
    {ι : Val} {F : TokFp} (hS : f.tyAt k = some S) (hk : k < f.size) (hpc : s.pc = f.pcOf k)
    (hI : Inv f T P s0 ι0 S s ι F) (hal : ∀ p ∈ f.callees, aligned p.1 4)
    (hG : ∀ p ∈ f.callees, p.1 = e → ∀ a s₁, (p.2.spec T).pre a s₁ →
      aligned (s₁.reg Reg.sp) 16 → G s₁) :
    CallsAt c e G D s := by
  intro _ _ off u₁ hi hx he
  obtain ⟨S', i, hS', hci, hk1⟩ := Fn.instr_spec hS (hinstr k hk)
  rw [hS] at hS'; cases hS'
  rw [hpc] at hi; rw [hi] at hci; cases hci
  simp only [Fn.instrAt, beq_self_eq_true, if_true] at hk1
  obtain ⟨g, hgm, a, hpre, hsp⟩ := Fn.callOk_pre hst hI hk1
  have hal' := hal _ hgm
  have hx' : NoCompiler.exec (.jal 1 off) s =
      some ((s.setReg 1 (s.pc + 4)).setPc (f.pcOf k + off.signExtend 64)) := by
    simp only [exec, jumpTo, hpc, hal', if_true]
  rw [hx] at hx'; cases hx'
  exact hG _ hgm (by simpa using he) a _ hpre hsp

theorem Fn.runObs (hst : f.StructSpec) {c : Code} (hinstr : ∀ k < f.size, f.instr c k = true)
    (hp : f.sig.isPartial = false) {D : Dom} (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, CalleeO c e G Dg p.1 (p.2.spec T) ∧ Dg.sub D ∧
      ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j))
    (hG : ∀ p ∈ f.callees, p.1 = e → ∀ a s₁, (p.2.spec T).pre a s₁ →
      aligned (s₁.reg Reg.sp) 16 → G s₁)
    {a : Val × TokFp} {s0 : State} (he : Entry D f.entry s0)
    (hι0r : ∀ r x, (r, x) ∈ f.regVar → f.entryVal a.1 s0 x = (s0.reg r).toNat)
    (hι0p : ∀ x ∈ f.sig.params, f.entryVal a.1 s0 x = a.1 x) :
    ∀ p : Nat × Val, ∀ (F : TokFp) S s, f.tyAt p.1 = some S → p.1 < f.size → s.pc = f.pcOf p.1 →
      Inv f T ((f.sig.spec T).perm a s0) s0 (f.entryVal a.1 s0) S s p.2 F →
      f.UnitFrame T a s0 F → ObsAfter c e G D s := by
  intro p
  refine WellFounded.induction (C := fun p : Nat × Val => ∀ (F : TokFp) S s, f.tyAt p.1 = some S →
      p.1 < f.size → s.pc = f.pcOf p.1 →
      Inv f T ((f.sig.spec T).perm a s0) s0 (f.entryVal a.1 s0) S s p.2 F →
      f.UnitFrame T a s0 F → ObsAfter c e G D s)
    (InvImage.wf (fun p : Nat × Val => f.rank p.1 p.2) LexN.wf) p ?_
  intro p ih
  obtain ⟨k, ι⟩ := p
  intro F S s hS hk hpc hI hUF
  simp only at hS hk hpc hI
  have hal : ∀ p ∈ f.callees, aligned p.1 4 := fun p hp => (hcall p hp).1
  exact f.runStep hst hinstr hDf he
    (Runner.obs (c := c) (e := e) (G := G) (Q := fun s => Final D s ∧ (f.sig.spec T).Done a s0 s)
      (fun _ h => h.1)) hcall hι0r hι0p hS hk hpc hI hUF
    (fun F1 S1 s' ι1 k' hpc' hI1 hUF1 hag he' => by
      rcases Fn.edge_cases _ he' with he' | he'
      · simp only [Bool.and_eq_true] at he'
        exact absurd (hI1.ent he'.2) (by simp [Constr.holds, Constr.eval])
      unfold Fn.edgeCore at he'
      split at he'
      · simp only [Bool.and_eq_true] at he'
        exact absurd (hI1.ent he'.2) (by simp [Constr.holds, Constr.eval])
      · rename_i S2 hS2
        obtain ⟨hk', hI2, hrk⟩ := f.edgeOk_sound hst he' hI1 hag
        exact ⟨Fn.callsAt_of_inv hst hinstr hS2 hk' hpc' hI2 hal hG,
          ih (k', _) (hrk hp k rfl) F1 S2 s' hS2 hk' hpc' hI2 hUF1⟩)

/-- **The soundness theorem with the call observation**: a function the checker accepts, whose
    callees meet `MeetsO`, meets `MeetsO`. -/
theorem Fn.check_soundO (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true)
    (hp : f.sig.isPartial = false) {D : Dom} (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, MeetsO c e G Dg p.1 T p.2 ∧ Dg.sub D ∧
      ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j))
    (hG : ∀ p ∈ f.callees, p.1 = e → ∀ a s₁, (p.2.spec T).pre a s₁ →
      aligned (s₁.reg Reg.sp) 16 → G s₁) :
    MeetsO c e G D f.entry T f.sig := by
  have hcall' : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, CalleeO c e G Dg p.1 (p.2.spec T) ∧
      Dg.sub D ∧ ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j) :=
    fun p hp' => let ⟨h1, Dg, hm, h2, h3⟩ := hcall p hp'; ⟨h1, Dg, hm, h2, h3⟩
  refine ⟨f.check_sound c T h hp hDf
    (fun p hp' => let ⟨h1, Dg, hm, h2, h3⟩ := hcall p hp'; ⟨h1, Dg, hm.1, h2, h3⟩), ?_⟩
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hso, hentry⟩, hinstr⟩ := h
  have hst := Fn.structOk_spec hso
  have hal : ∀ p ∈ f.callees, aligned p.1 4 := fun p hp => (hcall p hp).1
  intro a s0 he hpre
  have hI0 := f.entry_inv (T := T) hst he hpre
  rcases Fn.edge_cases _ hentry with hentry | hentry
  · simp only [Bool.and_eq_true] at hentry
    exact absurd (hI0.ent hentry.2) (by simp [Constr.holds, Constr.eval])
  unfold Fn.edgeCore at hentry
  split at hentry
  · simp only [Bool.and_eq_true] at hentry
    exact absurd (hI0.ent hentry.2) (by simp [Constr.holds, Constr.eval])
  · rename_i S0 hS0
    obtain ⟨hk0, hI1, -⟩ := f.edgeOk_sound hst hentry hI0 (ιpre := f.entryVal a.1 s0) (fun _ _ => rfl)
    have hpc0 : s0.pc = f.pcOf 0 := by simp [Fn.pcOf, he.pc]
    have hc0 : CallsAt c e G D s0 := Fn.callsAt_of_inv hst hinstr hS0 hk0 hpc0 hI1 hal hG
    have ho := Fn.runObs (f := f) hst hinstr hp hDf hcall' hG he (fun r x h => f.entryVal_reg hst a.1 s0 h)
      (fun x h => f.entryVal_param hst a.1 s0 h) (0, _) a.2 S0 s0 hS0 hk0 hpc0 hI1
      (Fn.unitFrame_entry a s0)
    intro u hu
    cases hu with
    | refl => exact hc0
    | step hd hst' rest => exact ho _ _ hd hst' rest

end callpre

/-! ## Theorem D with the observation -/

/-- **Theorem D with `MeetsO`**: every function of an accepted program meets `MeetsO`, given that
    every callee entered at `e` has a signature whose precondition gives `G`. -/
theorem Prog.check_soundO {c : Code} {T : TokEnv} {e : Word} {G : State → Prop} :
    ∀ (fs : List Fn) (E : NoCompiler.Typed.Env),
    (∀ f ∈ fs, ∀ p ∈ f.callees, p.1 = e → ∀ a s₁, (p.2.spec T).pre a s₁ →
      aligned (s₁.reg Reg.sp) 16 → G s₁) →
    (∀ x ∈ E, MeetsO c e G x.2.2 x.1 T x.2.1) → NoCompiler.Typed.Prog.check c E fs = true →
    ∀ x ∈ NoCompiler.Typed.Prog.env E fs, MeetsO c e G x.2.2 x.1 T x.2.1
  | [], _, _, hE, _ => hE
  | f :: fs, E, hsig, hE, h => by
    simp only [NoCompiler.Typed.Prog.check, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hc, hnp⟩, hcalls⟩, hrest⟩ := h
    refine Prog.check_soundO fs _ (fun g hg => hsig g (List.mem_cons_of_mem _ hg)) ?_ hrest
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have hso : f.structOk = true := by
        unfold Fn.check at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1
      have hst := Fn.structOk_spec hso
      refine Fn.check_soundO f c T hc hnp (fun k hk => Dom.mem_head (f.pcOf_mem hst hk)) ?_
        (hsig f (List.mem_cons_self ..))
      intro p hp
      have hq := List.all_eq_true.1 hcalls p hp
      cases hl : E.lookup p.1 with
      | none => rw [hl] at hq; cases hq
      | some q =>
      obtain ⟨σ, Dg⟩ := q
      rw [hl] at hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨⟨rfl, hap⟩, hal⟩ := hq
      refine ⟨hal, Dg, hE _ (lookup_mem hl), ?_, fun j hj => Fn.apart_sound hap hj⟩
      intro y hy
      unfold Dom.mem at hy ⊢
      obtain ⟨r, hr, hry⟩ := List.any_eq_true.1 hy
      refine List.any_eq_true.2 ⟨r, ?_, hry⟩
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, hp, ?_⟩)
      rw [hl]; exact hr
    · exact hE x hx

/-! ## The whole program from a `main` that never returns -/

section main
variable {c : Code} {e : Word} {G : State → Prop}

/-- A whole-program run from a state whose runs inside `D` only end by exiting stays inside `D`. -/
theorem steps_of_reach {Env : Walk.Env} {P : Perm} {D : Dom} {Q : State → Prop} {s0 : State}
    (hQ : ∀ m, Q m → m.exit ≠ none) (h : Reach c P D Q s0) :
    ∀ u, Walk.Reach Env c s0 u → Steps c D s0 u ∧ Reach c P D Q u := by
  intro u hu
  induction hu with
  | refl => exact ⟨.refl _, h⟩
  | @step u u' _ st ih =>
    obtain ⟨hs, hR⟩ := ih
    cases hR with
    | done hq =>
      obtain ⟨_, _, _, live⟩ := st.1.instrOk
      exact absurd live (hQ _ hq)
    | step hd hex hall =>
      obtain ⟨_, h₁⟩ := hex
      exact ⟨Steps.trans hs (.step hd st.1 (.refl _)), hall _ (h₁.restrict st.1)⟩

/-- **Call sites of the whole program**: from an admitted entry of a `main` that meets `MeetsO`
    and never returns (`post = false`), in every environment, each reachable live `jal ra` into
    `e` enters `e` in a state satisfying `G`. -/
theorem calls_of_main {Dm : Dom} {em : Word} {T : TokEnv} {σ : Sig}
    (hM : MeetsO c e G Dm em T σ) (hnr : σ.post = .ff) {s0 : State} {a : Val × TokFp}
    (he : Entry Dm em s0) (hpre : (σ.spec T).pre a s0) (Env : Walk.Env) :
    ∀ u, Walk.Reach Env c s0 u → u.exit = none → ∀ (off : BitVec 21) (u₁ : State),
      c.instr u.pc = some (.jal 1 off) → NoCompiler.exec (.jal 1 off) u = some u₁ →
      u₁.pc = e → G u₁ := by
  have hQ : ∀ m, (Final Dm m ∧ (σ.spec T).Done a s0 m) → m.exit ≠ none := by
    rintro m ⟨-, hd | hd⟩
    · obtain ⟨-, -, -, hpost⟩ := hd
      obtain ⟨ι', F', -, -, hph, -⟩ := hpost
      rw [hnr] at hph
      simp [Constr.holds, Constr.eval] at hph
    · exact hd.1
  intro u hu hx off u₁ hi hj hpc
  obtain ⟨hs, hR⟩ := steps_of_reach (Env := Env) hQ (hM.1 a s0 he hpre) u hu
  cases hR with
  | done hq => exact absurd hx (hQ _ hq)
  | step hd _ _ => exact hM.2 a s0 he hpre u hs hd hx off u₁ hi hj hpc

end main

end NoCompiler.Rel
