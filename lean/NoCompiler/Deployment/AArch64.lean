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

end NoCompiler.Deployment.AArch64
