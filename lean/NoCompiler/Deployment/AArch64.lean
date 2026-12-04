import NoCompiler.Deployment.Target
import NoCompiler.A64.Adequacy

namespace NoCompiler.Deployment.AArch64
open NoCompiler.A64

structure Ready {I W : Type} (target : Target I W Arm64.State) (code : Code)
    (grant : I → Arm64.State → Perm) : Prop where
  loaded : ∀ a w, target.legal a w → code.LoadedA (target.initial a w).mem
  mapped : ∀ a w, target.legal a w → Mapped (grant a (target.initial a w)) (target.initial a w).mem
  protectedCode : ∀ a w, target.legal a w → Protected code (grant a (target.initial a w))

def FinalPost (svc : Arm64.State → Arm64.State) (D : Dom) (s : Arm64.State)
    (Q : Arm64.State → Prop) : Prop :=
  ∀ t, A64.HwRun svc D s t → ¬ InD D t → Q t

def Guarantees (svc : Arm64.State → Arm64.State) (c : Code) (D : Dom) (P : Perm)
    (s : Arm64.State) (Q : Arm64.State → Prop) : Prop :=
  (∀ t, A64.HwRun svc D s t → InD D t →
    (∃ t', A64.HwStep svc t t') ∧ ∀ t', A64.HwStep svc t t' → A64.Step c P t t') ∧
  FinalPost svc D s Q ∧
  ¬ ∃ f : Nat → Arm64.State, f 0 = s ∧ ∀ n, InD D (f n) ∧ A64.HwStep svc (f n) (f (n+1))

theorem fromExec {I W : Type} {target : Target I W Arm64.State} {c : Code} {D : Dom}
    {grant : I → Arm64.State → Perm}
    (ready : Ready target c grant) {Q : I → Arm64.State → Arm64.State → Prop}
    {svc : Arm64.State → Arm64.State} (handler : A64.Adequacy.HandlerOk svc)
    (body : target.Covers fun a s => A64.Exec c (grant a s) D (Q a s) s)
    (a : I) (w : W) (legal : target.legal a w) :
    let s := target.initial a w
    Guarantees svc c D (grant a s) s (Q a s) := by
  have checked := body a w legal
  have loaded := ready.loaded a w legal
  have protect := ready.protectedCode a w legal
  exact ⟨fun _ r d => A64.Exec.hw_safe handler checked loaded protect r d,
    fun _ r d => A64.Exec.hw_final handler checked loaded protect r d,
    A64.Exec.hw_terminates handler checked loaded protect⟩

private theorem reachesExit {c : Code} {D : Dom} {P : Perm} {s : Arm64.State}
    {svc : Arm64.State → Arm64.State} (handler : A64.Adequacy.HandlerOk svc)
    {Q : Arm64.State → Prop}
    (run : A64.Exec c P D (fun t => ∃ status, t.status = .Exited status ∧ Q t) s)
    (loaded : c.LoadedA s.mem) (protect : Protected c P) :
    ∃ t, A64.HwRun svc D s t ∧ ∃ status, t.status = .Exited status ∧ Q t := by
  induction run with
  | done h => exact ⟨_, .refl, h.2⟩
  | step inside next _ ih =>
    obtain ⟨u, step⟩ := next
    obtain ⟨v, hw⟩ := A64.Adequacy.step_toHw svc loaded step
    have allowed := A64.Adequacy.hwStep_toStep handler loaded step hw
    obtain ⟨t, tail, post⟩ := ih v allowed (A64.Adequacy.step_loaded allowed protect loaded)
    exact ⟨t, .step inside hw tail, post⟩

/-- Whole-process safety in the model from an actual, live entry to normal exit. -/
theorem modelProcessFromExec {I W : Type} {target : Target I W Arm64.State} {c : Code} {D : Dom}
    {grant : I → Arm64.State → Perm} (ready : Ready target c grant)
    {svc : Arm64.State → Arm64.State} (handler : A64.Adequacy.HandlerOk svc)
    (a : I) (Q : Arm64.State → Arm64.State → Prop)
    (body : target.CoversInput a fun s => InD D s ∧
      A64.Exec c (grant a s) D (fun t => ∃ status, t.status = .Exited status ∧ Q s t) s) :
    (∃ w, target.legal a w) ∧ ∀ w, target.legal a w →
      let s := target.initial a w
      Guarantees svc c D (grant a s) s (fun t => ∃ status, t.status = .Exited status ∧ Q s t) ∧
      ∃ t, A64.HwRun svc D s t ∧ ∃ status, t.status = .Exited status ∧ Q s t := by
  refine ⟨body.1, fun w legal => ?_⟩
  have checked := (body.2 w legal).2
  have loaded := ready.loaded a w legal
  have protect := ready.protectedCode a w legal
  exact ⟨⟨fun _ r d => A64.Exec.hw_safe handler checked loaded protect r d,
    fun _ r d => A64.Exec.hw_final handler checked loaded protect r d,
    A64.Exec.hw_terminates handler checked loaded protect⟩,
    reachesExit handler checked loaded protect⟩

/-- Apply the process theorem to a separately specified deployment handoff. -/
theorem processAtHandoff {I W : Type} {target : Target I W Arm64.State} {c : Code} {D : Dom}
    {grant : I → Arm64.State → Perm} (ready : Ready target c grant)
    {svc : Arm64.State → Arm64.State} (handler : A64.Adequacy.HandlerOk svc)
    {handoff : I → Arm64.State → Prop} (represents : target.RepresentsHandoffs handoff)
    (a : I) (Q : Arm64.State → Arm64.State → Prop) (existsHandoff : ∃ s, handoff a s)
    (body : ∀ w, target.legal a w →
      let s := target.initial a w
      InD D s ∧ A64.Exec c (grant a s) D (fun t => ∃ status, t.status = .Exited status ∧ Q s t) s) :
    ∀ s, handoff a s →
      Guarantees svc c D (grant a s) s (fun t => ∃ status, t.status = .Exited status ∧ Q s t) ∧
      ∃ t, A64.HwRun svc D s t ∧ ∃ status, t.status = .Exited status ∧ Q s t := by
  have covers := (Target.coveredHandoffs
    (pre := fun s => InD D s ∧ A64.Exec c (grant a s) D (fun t => ∃ status, t.status = .Exited status ∧ Q s t) s)
    represents existsHandoff body).1
  intro s hs
  obtain ⟨w, legal, rfl⟩ := represents a s hs
  exact (modelProcessFromExec ready handler a Q covers).2 w legal

theorem fromVerifiedImg {I W : Type} {target : Target I W Arm64.State} {c : Code} {D : Dom}
    {entryPc : Word} {spec : A64.Spec I}
    (ready : Ready target c spec.perm) (verified : A64.VerifiedImg c D entryPc spec)
    {svc : Arm64.State → Arm64.State} (handler : A64.Adequacy.HandlerOk svc)
    (entry : target.Covers fun a s => A64.Entry D entryPc s ∧ spec.pre a s)
    (a : I) (w : W) (legal : target.legal a w) :
    let s := target.initial a w
    Guarantees svc c D (spec.perm a s) s (spec.Done a s) := by
  have h := entry a w legal
  exact verified.hw svc handler h.1 h.2 (ready.mapped a w legal)
    (ready.protectedCode a w legal) (ready.loaded a w legal)

def leftStep (svc : Arm64.State → Arm64.State) (s t : Arm64.State × Arm64.State) : Prop :=
  A64.HwStep svc s.1 t.1 ∧ s.2 = t.2
def rightStep (svc : Arm64.State → Arm64.State) (s t : Arm64.State × Arm64.State) : Prop :=
  A64.HwStep svc s.2 t.2 ∧ s.1 = t.1

private theorem leftRun {D : Dom} {svc : Arm64.State → Arm64.State} {s t : Arm64.State × Arm64.State}
    (run : Core.Run (leftStep svc) (fun p => InD D p.1) s t) :
    A64.HwRun svc D s.1 t.1 ∧ ¬ InD D t.1 := by
  induction run with
  | done h => exact ⟨.refl,h⟩
  | step inside step _ ih => exact ⟨.step inside step.1 ih.1,ih.2⟩

private theorem rightRun {D : Dom} {svc : Arm64.State → Arm64.State} {s t : Arm64.State × Arm64.State}
    (run : Core.Run (rightStep svc) (fun p => InD D p.2) s t) :
    A64.HwRun svc D s.2 t.2 ∧ ¬ InD D t.2 := by
  induction run with
  | done h => exact ⟨.refl,h⟩
  | step inside step _ ih => exact ⟨.step inside step.1 ih.1,ih.2⟩

theorem paired {I WL WR : Type} (left : Target I WL Arm64.State) (right : Target I WR Arm64.State)
    (DL DR : Dom) (a : I) {svcL svcR : Arm64.State → Arm64.State} {QL QR : Arm64.State → Prop}
    (obs : Arm64.State → Arm64.State → Prop)
    (postL : ∀ w, left.legal a w → FinalPost svcL DL (left.initial a w) QL)
    (postR : ∀ w, right.legal a w → FinalPost svcR DR (right.initial a w) QR)
    (correspond : ∀ s t, QL s → QR t → obs s t) :
    Core.PartialEquiv (leftStep svcL) (fun p => InD DL p.1) (rightStep svcR) (fun p => InD DR p.2)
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
    {left : Target I WL Arm64.State} {right : Target I WR Arm64.State}
    {cL cR : Code} {DL DR : Dom} {gL gR : I → Arm64.State → Perm}
    {svcL svcR : Arm64.State → Arm64.State}
    (handlerL : A64.Adequacy.HandlerOk svcL) (handlerR : A64.Adequacy.HandlerOk svcR)
    (readyL : Ready left cL gL) (readyR : Ready right cR gR)
    {handoffL handoffR : I → Arm64.State → Prop}
    (repL : left.RepresentsHandoffs handoffL) (repR : right.RepresentsHandoffs handoffR)
    (a : I) (hasL : ∃ s, handoffL a s) (hasR : ∃ s, handoffR a s)
    (obsL obsR : Arm64.State → O) (QL QR : Arm64.State → Arm64.State → Prop)
    (bodyL : ∀ w, left.legal a w → let s := left.initial a w
      InD DL s ∧ A64.Exec cL (gL a s) DL (fun t => ∃ status, t.status = .Exited status ∧ QL s t) s)
    (bodyR : ∀ w, right.legal a w → let s := right.initial a w
      InD DR s ∧ A64.Exec cR (gR a s) DR (fun t => ∃ status, t.status = .Exited status ∧ QR s t) s)
    (matchRuns : ∀ sL sR, handoffL a sL → handoffR a sR →
      CheckedTerminals (fun t => A64.HwRun svcL DL sL t ∧ (∃ status, t.status = .Exited status)) (QL sL) →
      CheckedTerminals (fun t => A64.HwRun svcR DR sR t ∧ (∃ status, t.status = .Exited status)) (QR sR) →
      (∀ l, (A64.HwRun svcL DL sL l ∧ (∃ status, l.status = .Exited status)) →
        ∃ r, (A64.HwRun svcR DR sR r ∧ (∃ status, r.status = .Exited status)) ∧ obsL l = obsR r) ∧
      (∀ r, (A64.HwRun svcR DR sR r ∧ (∃ status, r.status = .Exited status)) →
        ∃ l, (A64.HwRun svcL DL sL l ∧ (∃ status, l.status = .Exited status)) ∧ obsL l = obsR r)) :
    ∀ sL sR, handoffL a sL → handoffR a sR →
      Guarantees svcL cL DL (gL a sL) sL (fun t => ∃ status, t.status = .Exited status ∧ QL sL t) ∧
      Guarantees svcR cR DR (gR a sR) sR (fun t => ∃ status, t.status = .Exited status ∧ QR sR t) ∧
      (∃ t, A64.HwRun svcL DL sL t ∧ (∃ status, t.status = .Exited status)) ∧
      (∃ t, A64.HwRun svcR DR sR t ∧ (∃ status, t.status = .Exited status)) ∧
      ∀ o, (∃ t, A64.HwRun svcL DL sL t ∧ (∃ status, t.status = .Exited status) ∧ obsL t = o) ↔
           (∃ t, A64.HwRun svcR DR sR t ∧ (∃ status, t.status = .Exited status) ∧ obsR t = o) := by
  intro sL sR hL hR
  obtain ⟨safeL, tL, runL, exitL⟩ :=
    processAtHandoff readyL handlerL repL a QL hasL bodyL sL hL
  obtain ⟨safeR, tR, runR, exitR⟩ :=
    processAtHandoff readyR handlerR repR a QR hasR bodyR sR hR
  obtain ⟨statusL, normalL, _⟩ := exitL
  obtain ⟨statusR, normalR, _⟩ := exitR
  have progressL : ∃ t, A64.HwRun svcL DL sL t ∧ (∃ status, t.status = .Exited status) := ⟨tL, runL, statusL, normalL⟩
  have progressR : ∃ t, A64.HwRun svcR DR sR t ∧ (∃ status, t.status = .Exited status) := ⟨tR, runR, statusR, normalR⟩
  have postL l (hl : A64.HwRun svcL DL sL l ∧ ∃ status, l.status = .Exited status) : QL sL l := by
    obtain ⟨status, h⟩ := hl.2
    have final : ¬ InD DL l := by
      intro inside
      simp [InD, h] at inside
    obtain ⟨_, _, post⟩ := safeL.2.1 l hl.1 final
    exact post
  have postR r (hr : A64.HwRun svcR DR sR r ∧ ∃ status, r.status = .Exited status) : QR sR r := by
    obtain ⟨status, h⟩ := hr.2
    have final : ¬ InD DR r := by
      intro inside
      simp [InD, h] at inside
    obtain ⟨_, _, post⟩ := safeR.2.1 r hr.1 final
    exact post
  obtain ⟨matchL, matchR⟩ := matchRuns sL sR hL hR
    ⟨progressL, postL⟩ ⟨progressR, postR⟩
  refine ⟨safeL, safeR, progressL, progressR, fun o => ?_⟩
  simp only [← and_assoc]
  exact terminalObservations_iff obsL obsR matchL matchR o

end NoCompiler.Deployment.AArch64
