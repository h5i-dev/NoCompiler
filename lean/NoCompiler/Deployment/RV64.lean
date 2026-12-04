import NoCompiler.Deployment.Binding
import NoCompiler.Deployment.Target

/-! Specialization of the deployment interface to the current RV64 hardware
adequacy model. A proof may start at a function entry or at a process entry
whose executable never returns to a caller. -/
namespace NoCompiler.Deployment.RV64

structure Pages where
  read : Word → Prop
  write : Word → Prop
  exec : Word → Prop
  wx : ∀ a, write a → ¬ exec a

/-- Ownership/capabilities come from the verified ABI and allocator. A byte
being mapped does not supply an ownership grant. -/
def Pages.containsGrant (pages : Pages) (grant : Perm) : Prop :=
  (∀ a, grant.readable a → pages.read a) ∧ (∀ a, grant.writable a → pages.write a)

theorem Pages.protect {c : Code} {pages : Pages} {p : Perm}
    (maps : ∀ a, c.mem a → pages.exec a) (owns : pages.containsGrant p) : Protected c p :=
  fun a wr inside => pages.wx a (owns.2 a wr) (maps a inside)

structure Ready {I W : Type} (target : Target I W State) (code : Code) (domain : Dom)
    (pages : I → W → Pages) (grant : I → State → Perm) : Prop where
  aligned : aligned code.base 4
  loaded : ∀ a w, target.legal a w → code.Loaded (target.initial a w).mem
  executable : ∀ a w, target.legal a w → ∀ x, code.mem x → (pages a w).exec x
  capabilities : ∀ a w, target.legal a w →
    (pages a w).containsGrant (grant a (target.initial a w))

def FinalPost (D : Dom) (s : State) (Q : State → Prop) : Prop :=
  ∀ t, HwRun D s t → Final D t → Q t

def Guarantees (c : Code) (D : Dom) (P : Perm) (s : State) (Q : State → Prop) : Prop :=
  (∀ t, HwRun D s t → D.mem t.pc → t.exit = none →
    (∃ t', HwStep t t') ∧ ∀ t', HwStep t t' → Step c P t t') ∧
  FinalPost D s Q ∧
  ¬ ∃ f : Nat → State, f 0 = s ∧ ∀ n, D.mem (f n).pc ∧ HwStep (f n) (f (n+1))

/-- The existing `Exec` theorem is replayed at *every* legal target placement.
An OS entry that does not return need not invent an ABI return address. -/
theorem fromExec {I W : Type} {target : Target I W State} {c : Code} {D : Dom}
    {pages : I → W → Pages} {grant : I → State → Perm}
    (ready : Ready target c D pages grant) {Q : I → State → State → Prop}
    (body : target.Covers fun a s => Exec c (grant a s) D (Q a s) s)
    (a : I) (w : W) (legal : target.legal a w) :
    let s := target.initial a w
    Guarantees c D (grant a s) s (Q a s) := by
  let s := target.initial a w
  have checked := body a w legal
  have loaded := ready.loaded a w legal
  have protect := Pages.protect (ready.executable a w legal) (ready.capabilities a w legal)
  exact ⟨fun _ h d live => checked.hw_safe loaded protect ready.aligned h d live,
    fun _ h endOfRun => checked.hw_final loaded protect h endOfRun,
    checked.hw_terminates loaded protect⟩

private theorem reachesExit {c : Code} {D : Dom} {P : Perm} {s : State}
    {Q : State → Prop} (run : Exec c P D (fun t => t.exit ≠ none ∧ Q t) s)
    (loaded : c.Loaded s.mem) (protect : Protected c P) (align : aligned c.base 4) :
    ∃ t, HwRun D s t ∧ t.exit ≠ none ∧ Q t := by
  induction run with
  | done h => exact ⟨_, .refl, h.2⟩
  | step inside next _ ih =>
    obtain ⟨u, step⟩ := next
    obtain ⟨t, tail, post⟩ := ih u step (step.loaded protect loaded)
    exact ⟨t, .step inside (step.toHw loaded align) tail, post⟩

/-- Whole-process safety in the model requires a live entry inside the verified domain
and an actual exit on every terminal path, including domain escapes. -/
theorem modelProcessFromExec {I W : Type} {target : Target I W State} {c : Code} {D : Dom}
    {pages : I → W → Pages} {grant : I → State → Perm} (ready : Ready target c D pages grant)
    (a : I) (Q : State → State → Prop)
    (body : target.CoversInput a fun s => D.mem s.pc ∧ s.exit = none ∧
      Exec c (grant a s) D (fun t => t.exit ≠ none ∧ Q s t) s) :
    (∃ w, target.legal a w) ∧ ∀ w, target.legal a w →
      let s := target.initial a w
      Guarantees c D (grant a s) s (fun t => t.exit ≠ none ∧ Q s t) ∧
      ∃ t, HwRun D s t ∧ t.exit ≠ none ∧ Q s t := by
  refine ⟨body.1, fun w legal => ?_⟩
  have checked := (body.2 w legal).2.2
  have loaded := ready.loaded a w legal
  have protect := Pages.protect (ready.executable a w legal) (ready.capabilities a w legal)
  exact ⟨⟨fun _ h d live => checked.hw_safe loaded protect ready.aligned h d live,
    fun _ h final => checked.hw_final loaded protect h final,
    checked.hw_terminates loaded protect⟩, reachesExit checked loaded protect ready.aligned⟩

/-- Apply the process theorem to a separately specified deployment handoff.
An actual deployment must supply the model correspondence proof here. -/
theorem processAtHandoff {I W : Type} {target : Target I W State} {c : Code} {D : Dom}
    {pages : I → W → Pages} {grant : I → State → Perm} (ready : Ready target c D pages grant)
    {handoff : I → State → Prop} (represents : target.RepresentsHandoffs handoff)
    (a : I) (Q : State → State → Prop) (existsHandoff : ∃ s, handoff a s)
    (body : ∀ w, target.legal a w →
      let s := target.initial a w
      D.mem s.pc ∧ s.exit = none ∧ Exec c (grant a s) D (fun t => t.exit ≠ none ∧ Q s t) s) :
    ∀ s, handoff a s →
      Guarantees c D (grant a s) s (fun t => t.exit ≠ none ∧ Q s t) ∧
      ∃ t, HwRun D s t ∧ t.exit ≠ none ∧ Q s t := by
  have covers := (Target.coveredHandoffs
    (pre := fun s => D.mem s.pc ∧ s.exit = none ∧ Exec c (grant a s) D (fun t => t.exit ≠ none ∧ Q s t) s)
    represents existsHandoff body).1
  intro s hs
  obtain ⟨w, legal, rfl⟩ := represents a s hs
  exact (modelProcessFromExec ready a Q covers).2 w legal

/-- A returning function additionally needs its real ABI entry. A checked
caller proof can supply `entry`; page placement supplies neither LR nor Pre. -/
theorem fromVerifiedImg {I W : Type} {target : Target I W State} {c : Code} {D : Dom}
    {entryPc : Word} {spec : Spec I} {pages : I → W → Pages}
    (ready : Ready target c D pages spec.perm)
    (verified : VerifiedImg c D entryPc spec)
    (entry : target.Covers fun a s => Entry D entryPc s ∧ spec.pre a s)
    (a : I) (w : W) (legal : target.legal a w) :
    let s := target.initial a w
    Guarantees c D (spec.perm a s) s (spec.Done a s) := by
  have actual := entry a w legal
  exact verified.hw a _ actual.1 actual.2 (ready.loaded a w legal)
    (Pages.protect (ready.executable a w legal) (ready.capabilities a w legal)) ready.aligned

/-- Product machine for applying the existing ISA-independent PartialEquiv
to two separately loaded programs. Neither side changes the other state. -/
def leftStep (s t : State × State) : Prop := HwStep s.1 t.1 ∧ s.2 = t.2
def rightStep (s t : State × State) : Prop := HwStep s.2 t.2 ∧ s.1 = t.1

private theorem leftRun {D : Dom} {s t : State × State}
    (run : Core.Run leftStep (fun p => ¬ Final D p.1) s t) :
    HwRun D s.1 t.1 ∧ Final D t.1 := by
  induction run with
  | done h => exact ⟨.refl, Classical.byContradiction h⟩
  | step inside step _ ih =>
    have d : D.mem _ := Classical.byContradiction fun h => inside (.inl h)
    exact ⟨.step d step.1 ih.1,ih.2⟩

private theorem rightRun {D : Dom} {s t : State × State}
    (run : Core.Run rightStep (fun p => ¬ Final D p.2) s t) :
    HwRun D s.2 t.2 ∧ Final D t.2 := by
  induction run with
  | done h => exact ⟨.refl, Classical.byContradiction h⟩
  | step inside step _ ih =>
    have d : D.mem _ := Classical.byContradiction fun h => inside (.inl h)
    exact ⟨.step d step.1 ih.1,ih.2⟩

/-- Both legal choices share the logical input and satisfy a proved
observation relation. The theorem never identifies their addresses or
substitutes a weaker observation for the requested relation. -/
theorem paired {I WL WR : Type} (left : Target I WL State) (right : Target I WR State)
    (DL DR : Dom) (a : I) {QL QR : State → Prop} (obs : State → State → Prop)
    (postL : ∀ w, left.legal a w → FinalPost DL (left.initial a w) QL)
    (postR : ∀ w, right.legal a w → FinalPost DR (right.initial a w) QR)
    (correspond : ∀ s t, QL s → QR t → obs s t) :
    Core.PartialEquiv leftStep (fun p => ¬ Final DL p.1) rightStep (fun p => ¬ Final DR p.2)
      id id (fun p => ∃ wL wR, left.legal a wL ∧ right.legal a wR ∧
        p.1 = left.initial a wL ∧ p.2 = right.initial a wR)
      (fun _ l r => obs l.1 r.2) := by
  intro init l r h ls rs
  obtain ⟨wL,wR,vL,vR,eL,eR⟩ := h
  obtain ⟨runL,finalL⟩ := leftRun ls
  obtain ⟨runR,finalR⟩ := rightRun rs
  exact correspond _ _ (postL wL vL _ (eL ▸ runL) finalL) (postR wR vR _ (eR ▸ runR) finalR)

/-- Safety, normal termination, and equality of terminal observations for
both concrete handoffs. The same logical input can admit independent layouts.
The matching proof can choose a corresponding run in each direction. -/
theorem processPairAtHandoff {I WL WR O : Type}
    {left : Target I WL State} {right : Target I WR State}
    {cL cR : Code} {DL DR : Dom} {gL gR : I → State → Perm}
    {pL : I → WL → Pages} {pR : I → WR → Pages}
    (readyL : Ready left cL DL pL gL) (readyR : Ready right cR DR pR gR)
    {handoffL handoffR : I → State → Prop}
    (repL : left.RepresentsHandoffs handoffL) (repR : right.RepresentsHandoffs handoffR)
    (a : I) (hasL : ∃ s, handoffL a s) (hasR : ∃ s, handoffR a s)
    (obsL obsR : State → O) (QL QR : State → State → Prop)
    (bodyL : ∀ w, left.legal a w → let s := left.initial a w
      DL.mem s.pc ∧ s.exit = none ∧ Exec cL (gL a s) DL (fun t => t.exit ≠ none ∧ QL s t) s)
    (bodyR : ∀ w, right.legal a w → let s := right.initial a w
      DR.mem s.pc ∧ s.exit = none ∧ Exec cR (gR a s) DR (fun t => t.exit ≠ none ∧ QR s t) s)
    (matchRuns : ∀ sL sR, handoffL a sL → handoffR a sR →
      CheckedTerminals (fun t => HwRun DL sL t ∧ t.exit ≠ none) (QL sL) →
      CheckedTerminals (fun t => HwRun DR sR t ∧ t.exit ≠ none) (QR sR) →
      (∀ l, (HwRun DL sL l ∧ l.exit ≠ none) →
        ∃ r, (HwRun DR sR r ∧ r.exit ≠ none) ∧ obsL l = obsR r) ∧
      (∀ r, (HwRun DR sR r ∧ r.exit ≠ none) →
        ∃ l, (HwRun DL sL l ∧ l.exit ≠ none) ∧ obsL l = obsR r)) :
    ∀ sL sR, handoffL a sL → handoffR a sR →
      Guarantees cL DL (gL a sL) sL (fun t => t.exit ≠ none ∧ QL sL t) ∧
      Guarantees cR DR (gR a sR) sR (fun t => t.exit ≠ none ∧ QR sR t) ∧
      (∃ t, HwRun DL sL t ∧ t.exit ≠ none) ∧
      (∃ t, HwRun DR sR t ∧ t.exit ≠ none) ∧
      ∀ o, (∃ t, HwRun DL sL t ∧ t.exit ≠ none ∧ obsL t = o) ↔
           (∃ t, HwRun DR sR t ∧ t.exit ≠ none ∧ obsR t = o) := by
  intro sL sR hL hR
  obtain ⟨safeL, tL, runL, exitL⟩ :=
    processAtHandoff readyL repL a QL hasL bodyL sL hL
  obtain ⟨safeR, tR, runR, exitR⟩ :=
    processAtHandoff readyR repR a QR hasR bodyR sR hR
  have progressL : ∃ t, HwRun DL sL t ∧ t.exit ≠ none := ⟨tL, runL, exitL.1⟩
  have progressR : ∃ t, HwRun DR sR t ∧ t.exit ≠ none := ⟨tR, runR, exitR.1⟩
  have postL l (hl : HwRun DL sL l ∧ l.exit ≠ none) : QL sL l :=
    (safeL.2.1 l hl.1 (.inr hl.2)).2
  have postR r (hr : HwRun DR sR r ∧ r.exit ≠ none) : QR sR r :=
    (safeR.2.1 r hr.1 (.inr hr.2)).2
  obtain ⟨matchL, matchR⟩ := matchRuns sL sR hL hR
    ⟨progressL, postL⟩ ⟨progressR, postR⟩
  refine ⟨safeL, safeR, progressL, progressR, fun o => ?_⟩
  simp only [← and_assoc]
  exact terminalObservations_iff obsL obsR matchL matchR o

end NoCompiler.Deployment.RV64
