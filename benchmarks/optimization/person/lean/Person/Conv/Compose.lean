import NoCompiler.Deployment.RV64.Liveness.DeadStack
import NoCompiler.Rel.Reorder.Certificate
import NoCompiler.ISA.RV64.Rel.LoweredSound
import NoCompiler.ISA.RV64.Rel.Composition.CallProof
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # ConvPerChannel's region equivalence, composed at the loop heads (hand route)

`fastEquiv_of_regionEqVZ` (Person.Conv.FastPath.Equiv) needs `RegionEqVZ cL cR Drc ec Pr V N`. Two steps:

1. `regionEqVZ_of_same`: from a *same-start* equivalence (both codes run from one state). The
   original's typed `Exec` under a permission whose readable bytes miss `Z` (its typed proof,
   `hexL`) gives the `Exec` part (G1) and, by `run_congrZ`, moves the original's run from `l`
   to the candidate's start `r` (they differ only on `Z`, G4).
2. `same_of_reorder`: the same-start equivalence from `ReorderCert.sound` at the loop heads. Named
   hypotheses: the two sides reach their heads (`hheads`: the prologues, R's prelude), the
   candidate's `Exec` (`hexR`, its typed proof, G2), and from the exits to the ends (`hepi`, the
   epilogues from the exit cuts, G3). The runs inside the reorder's domains use the reorder's
   codes, which agree with the region's there (`hagL`, `hagR`).
-/

namespace Person.Conv.Compose
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ run_congrZ)
open NoCompiler.Rel.Reorder

/-! ## Runs: determinism, suffixes, a smaller domain -/

/-- Without `ecall` in the domain the fixed-width machine is deterministic there. -/
theorem det_stepOf {c : Code} {D : Dom} (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall) :
    Core.Det (stepOf c) (inDom D) := by
  intro s a b hs ha hb
  cases ha with
  | sys _ hi _ _ => exact absurd hi (hne s hs)
  | exec _ hi _ he =>
    cases hb with
    | sys _ hi' _ _ => exact absurd hi' (hne s hs)
    | exec _ hi' _ he' =>
      rw [hi] at hi'; cases hi'
      rw [he] at he'; cases he'; rfl

/-- The rest of a deterministic finished run from a state it passes. -/
theorem run_suffix {σ : Type} {step : σ → σ → Prop} {inD : σ → Prop} (hd : Core.Det step inD)
    {s u f : σ} (hs : Core.Steps step inD s u) (run : Core.Run step inD s f) :
    Core.Run step inD u f := by
  induction hs with
  | refl => exact run
  | step hin st _ ih =>
    cases run with
    | done hn => exact absurd hin hn
    | step _ st' rest => exact ih (hd _ _ _ hin st' st ▸ rest)

theorem steps_congr {σ : Type} {step step' : σ → σ → Prop} {inD inD' : σ → Prop}
    (h : ∀ s t, inD s → step s t → inD' s ∧ step' s t) {s u : σ} (hs : Core.Steps step inD s u) :
    Core.Steps step' inD' s u := by
  induction hs with
  | refl => exact .refl _
  | step hin st _ ih => exact .step (h _ _ hin st).1 (h _ _ hin st).2 ih

/-- A step only reads the instruction at its pc. -/
theorem step_code {c c' : Code} {P : Perm} {u v : State} (hc : c.instr u.pc = c'.instr u.pc)
    (st : Step c P u v) : Step c' P u v := by
  cases st with
  | exec hx hi hok he => exact .exec hx (hc ▸ hi) hok he
  | sys hx hi hok hs => exact .sys hx (hc ▸ hi) hok hs

/-- A finished run in `D` has a first part in a smaller domain `D'`, run by a code that agrees
    with it on `D'`, and the rest in `D`. -/
theorem run_restrict {c c' : Code} {D D' : Dom}
    (hag : ∀ u, inDom D' u → inDom D u ∧ c'.instr u.pc = c.instr u.pc) {u f : State}
    (run : Core.Run (stepOf c) (inDom D) u f) :
    ∃ n sf, Core.Run.N (stepOf c') (inDom D') n u sf ∧ Core.Run (stepOf c) (inDom D) sf f := by
  induction run with
  | @done s hn =>
    exact ⟨0, s, .done (fun h => hn (hag s h).1), .done hn⟩
  | @step s s1 _ hin st rest ih =>
    by_cases h : inDom D' s
    · obtain ⟨n, sf, hn, hr⟩ := ih
      exact ⟨n + 1, sf, .step h (step_code (hag s h).2.symm st) hn, hr⟩
    · exact ⟨0, s, .done h, .step hin st rest⟩

/-! ## 1. The region equivalence from a same-start equivalence -/

/-- Agreement but for `Z`, then agreement observing `V` but for `Z1`: agreement observing `V` but
    for both. -/
theorem agZ_trans_mAgree {V : NoCompiler.ISA.RV64.Lowering.Reg → Bool} {Z Z1 : Word → Prop} {a b c : State}
    (h1 : AgZ Z a b) (h2 : MAgree V (fun _ => true) Z1 (NoCompiler.ISA.RV64.Lowering.view b) (NoCompiler.ISA.RV64.Lowering.view c)) :
    MAgree V (fun _ => true) (fun x => Z x ∨ Z1 x) (NoCompiler.ISA.RV64.Lowering.view a) (NoCompiler.ISA.RV64.Lowering.view c) :=
  ⟨fun r hr => (h1.reg r rfl).trans (h2.reg r hr), fun f hf => (h1.flag f rfl).trans (h2.flag f hf),
    fun x hx => (h1.mem x (fun h => hx (Or.inl h))).trans (h2.mem x (fun h => hx (Or.inr h))),
    h1.pc.trans h2.pc, h1.aux.trans h2.aux⟩

/-- **The region equivalence from a same-start one.** `hexL`: the original's `Exec` in `D` under a
    permission that cannot read `Z` (its typed proof); `hsame`: from any state `s` equal to an
    entry `l` but for `Z`, both codes' runs from `s` agree observing `V` but for the stack zone
    of `l`. -/
theorem regionEqVZ_of_same {cL cR : Code} {D : Dom} {e : Word}
    {Pr : (Word → Prop) → State → Prop} {V : NoCompiler.ISA.RV64.Lowering.Reg → Bool} {N : Nat}
    (hne : ∀ u, inDom D u → cL.instr u.pc ≠ some .ecall)
    (hexL : ∀ Z l, Entry D e l → Pr Z l →
      ∃ P : Perm, (∀ x, P.readable x → ¬ Z x) ∧ Core.Exec (Step cL P) (inDom D) (fun _ => True) l)
    (hsame : ∀ Z l s, Entry D e l → Pr Z l → AgZ Z l s →
      ∀ s', Core.Run (stepOf cL) (inDom D) s s' →
        ∃ r', Core.Run (stepOf cR) (inDom D) s r' ∧
          MAgree V (fun _ => true) (fun x => (NoCompiler.ISA.RV64.Spec.stackRegion l N).mem x)
            (NoCompiler.ISA.RV64.Lowering.view s') (NoCompiler.ISA.RV64.Lowering.view r')) :
    RegionEqVZ cL cR D e Pr V N := by
  intro Z l r he hp ag
  obtain ⟨P, hP, hx⟩ := hexL Z l he hp
  refine ⟨?_, fun l' run => ?_⟩
  · exact (Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩)
      (hx.lift (fun _ h => h) (fun _ _ h => h.mono (Machine.Perm.le_top P))
        (fun _ _ _ ⟨_, h1⟩ h' => h1.restrict h')))
  · obtain ⟨t', runT, agT⟩ := run_congrZ hP hne run hx ag
    obtain ⟨r', runR, obs⟩ := hsame Z l r he hp ag t' runT
    exact ⟨r', runR, agZ_trans_mAgree agT obs⟩

/-! ## The bodies' typing, as tool-checked hypotheses

Route ① takes each body's typing as a tool-checked hypothesis (the Rust typed checker accepted
it), stated as `ISA.RV64.Typed.Meets c D e T σ`, and lists it among the assumptions like the image scans.
`exec_of_meets` turns it into what the composition uses: from an entry state satisfying the
signature's precondition, the run in `D` under the signature's permission exists (`Exec`); with
that permission's readable bytes outside `Z`, it is `hexL`'s form. -/

/-- **A typed body's run**: `ISA.RV64.Typed.Meets` gives `Exec` in the domain under the signature's
    permission, from any entry satisfying its precondition. -/
theorem exec_of_meets {c : Code} {D : Dom} {e : Word} {T : Typed.TokEnv} {σ : Typed.Sig}
    (hm : ISA.RV64.Typed.Meets c D e T σ) {a} {s : State} (he : Entry D e s) (hp : (σ.spec T).pre a s) :
    Core.Exec (Step c ((σ.spec T).perm a s)) (inDom D) (fun _ => True) s :=
  Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩) (exec_iff_core_live.mp (hm a s he hp))

/-- `hexL`'s form from the original's typing: a precondition witness whose permission reads
    nothing in `Z` (`sigPreRdV`'s second half). -/
theorem hexL_of_meets {c : Code} {D : Dom} {e : Word} {T : Typed.TokEnv} {σ : Typed.Sig}
    (hm : ISA.RV64.Typed.Meets c D e T σ) {Z : Word → Prop} {s : State} (he : Entry D e s)
    (hpre : ∃ a, (σ.spec T).pre a s ∧ ∀ y, ((σ.spec T).perm a s).readable y → ¬ Z y) :
    ∃ P : Perm, (∀ x, P.readable x → ¬ Z x) ∧ Core.Exec (Step c P) (inDom D) (fun _ => True) s := by
  obtain ⟨a, hp, hrd⟩ := hpre
  exact ⟨_, hrd, exec_of_meets hm he hp⟩

/-- `hexR`'s form from the candidate's typing (any permission: the run under it is a run). -/
theorem hexR_of_meets {c : Code} {D : Dom} {e : Word} {T : Typed.TokEnv} {σ : Typed.Sig}
    (hm : ISA.RV64.Typed.Meets c D e T σ) {s : State} (he : Entry D e s) (hpre : ∃ a, (σ.spec T).pre a s) :
    Core.Exec (stepOf c) (inDom D) (fun _ => True) s := by
  obtain ⟨a, hp⟩ := hpre
  exact (exec_of_meets hm he hp).lift (fun _ h => h) (fun _ _ h => h.mono (Machine.Perm.le_top _))
    (fun _ _ _ ⟨_, h1⟩ h' => h1.restrict h')

/-! ## 2. The same-start equivalence from the reorder certificate -/

section
variable {cL cR cLr cRr : Code} {D DL DR : Dom} {R : ReorderCert}
  {dec : Path → Tm → Option Bool}

/-- **Composition at the heads.** From any start `s` with `Q s`: both sides reach their heads
    (`hheads`, with the head invariants at rank 0 over one valuation `w0` tied to `s` by `W`, and
    memories equal outside the zone); the reorder certificate takes them to their exits; from the
    exits both finish related by `Obs` (`hepi`). The candidate's run exists by `hexR`. -/
theorem same_of_reorder (hdec : DecSound dec) (hck : R.check NoCompiler.ISA.RV64.Rel.Lowered.isa dec cLr DL cRr DR = true)
    (hcc : Gen.CallsOk NoCompiler.ISA.RV64.Rel.Lowered.mach NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (R.left.cfg NoCompiler.ISA.RV64.Rel.Lowered.isa cLr DL) ∧ Gen.CallsOk NoCompiler.ISA.RV64.Rel.Lowered.mach NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (R.right.cfg NoCompiler.ISA.RV64.Rel.Lowered.isa cRr DR))
    (hlk : R.LinksOk NoCompiler.ISA.RV64.Rel.Lowered.isa)
    (hagL : ∀ u, inDom DL u → inDom D u ∧ cLr.instr u.pc = cL.instr u.pc)
    (hagR : ∀ u, inDom DR u → inDom D u ∧ cRr.instr u.pc = cR.instr u.pc)
    (hneL : ∀ u, inDom D u → cL.instr u.pc ≠ some .ecall)
    (hneR : ∀ u, inDom D u → cR.instr u.pc ≠ some .ecall)
    (Q : State → Prop) (W : State → (Nat → Word) → Prop) (Obs : State → State → State → Prop)
    (hexR : ∀ s, Q s → Core.Exec (stepOf cR) (inDom D) (fun _ => True) s)
    (hheads : ∀ s, Q s → ∃ w0 NL NR u0 v0, W s w0 ∧ 0 < NL ∧ 0 < NR ∧
      Core.Steps (stepOf cL) (inDom D) s u0 ∧ Core.Steps (stepOf cR) (inDom D) s v0 ∧
      R.left.Inv NoCompiler.ISA.RV64.Rel.Lowered.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NL 0 u0 ∧
      R.right.Inv NoCompiler.ISA.RV64.Rel.Lowered.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NR 0 v0 ∧
      ∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u0.mem x = v0.mem x)
    (hepi : ∀ s w0 uE vE, Q s → W s w0 →
      R.left.Exit NoCompiler.ISA.RV64.Rel.Lowered.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 uE → R.right.Exit NoCompiler.ISA.RV64.Rel.Lowered.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 vE →
      (∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → uE.mem x = vE.mem x) →
      ∀ l' r', Core.Run (stepOf cL) (inDom D) uE l' → Core.Run (stepOf cR) (inDom D) vE r' →
        Obs s l' r') :
    ∀ s, Q s → ∀ s', Core.Run (stepOf cL) (inDom D) s s' →
      ∃ r', Core.Run (stepOf cR) (inDom D) s r' ∧ Obs s s' r' := by
  intro s hq s' runL
  obtain ⟨rr, runR, -⟩ := Core.Exec.run (hexR s hq)
  obtain ⟨w0, NL, NR, u0, v0, hw, hNL, hNR, su, sv, hiL, hiR, h0⟩ := hheads s hq
  have dL := det_stepOf hneL
  have dR := det_stepOf hneR
  have rL := run_suffix dL su runL
  have rR := run_suffix dR sv runR
  obtain ⟨nL, sfL, nrL, -⟩ := run_restrict hagL rL
  obtain ⟨nR, sfR, nrR, -⟩ := run_restrict hagR rR
  obtain ⟨uE, vE, heL, heR, suE, svE, hm, -, -⟩ :=
    ReorderCert.sound (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) NoCompiler.ISA.RV64.Rel.Lowered.sym hdec hck hlk hcc w0 hNL hNR hiL hiR nrL nrR h0
  have suE' : Core.Steps (stepOf cL) (inDom D) u0 uE :=
    steps_congr (fun u _ h st => ⟨(hagL u h).1, step_code (hagL u h).2 st⟩) suE
  have svE' : Core.Steps (stepOf cR) (inDom D) v0 vE :=
    steps_congr (fun u _ h st => ⟨(hagR u h).1, step_code (hagR u h).2 st⟩) svE
  exact ⟨rr, runR, hepi s w0 uE vE hq hw heL heR hm s' rr (run_suffix dL suE' rL)
    (run_suffix dR svE' rR)⟩

end

end Person.Conv.Compose
