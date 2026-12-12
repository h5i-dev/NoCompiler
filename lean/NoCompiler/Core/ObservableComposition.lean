import NoCompiler.Core.RelComposition

namespace NoCompiler.Core

variable {S A : Type}

/-- A productive invariant witnesses an actual infinite execution. -/
def Diverges (step : S → S → Prop) (live : S → Prop) (start : S) : Prop :=
  ∃ P : S → Prop, P start ∧ ∀ s, P s → live s ∧ ∃ t, step s t ∧ P t

theorem Diverges.not_exec {step : S → S → Prop} {live : S → Prop} {s : S}
    (infinite : Diverges step live s) : ¬ Exec step live (fun _ => True) s := by
  obtain ⟨P, initial, next⟩ := infinite
  intro total
  induction total with
  | done h => exact h.1 (next _ initial).1
  | step _ _ _ ih =>
    obtain ⟨_, t, transition, stays⟩ := next _ initial
    exact ih t transition stays

/-- Progress is needed here: a stuck execution alone is not divergence. -/
theorem diverges_of_not_exec {step : S → S → Prop} {live : S → Prop} {s : S}
    (progress : ∀ u, live u → ∃ v, step u v)
    (nonterminating : ¬ Exec step live (fun _ => True) s) : Diverges step live s := by
  classical
  refine ⟨fun u => ¬ Exec step live (fun _ => True) u, nonterminating, ?_⟩
  intro u no
  have active : live u := Classical.byContradiction fun finished => no (.done ⟨finished, trivial⟩)
  refine ⟨active, ?_⟩
  apply Classical.byContradiction
  intro none
  apply no
  exact .step active (progress _ active)
    (fun v st => Classical.byContradiction fun nv => none ⟨v, st, nv⟩)

def TracePrefix (a b : List A) : Prop := ∃ tail, b = a ++ tail

theorem TracePrefix.trans {a b c : List A} (ab : TracePrefix a b) (bc : TracePrefix b c) :
    TracePrefix a c := by
  obtain ⟨x, rfl⟩ := ab
  obtain ⟨y, rfl⟩ := bc
  exact ⟨x ++ y, List.append_assoc _ _ _⟩

def Prefixes (step : S → S → Prop) (live : S → Prop) (trace : S → List A) (s : S) (events : List A) :
    Prop := ∃ t, Steps step live s t ∧ TracePrefix events (trace t)

private theorem trace_steps {step : S → S → Prop} {live : S → Prop} {trace : S → List A}
    (monotone : ∀ u v, step u v → TracePrefix (trace u) (trace v))
    {u v} (path : Steps step live u v) : TracePrefix (trace u) (trace v) := by
  induction path with
  | refl => exact ⟨[], by simp⟩
  | step _ h _ ih => exact (monotone _ _ h).trans ih

/-- A boundary certificate advances both machines and preserves their
relation. Individual instructions inside a replacement need not align. -/
def JointProgress (stepL stepR : S → S → Prop) (live : S → Prop) (Inv : S → S → Prop) : Prop :=
  ∀ l r, Inv l r → live l →
    ∃ l1 l' r1 r', stepL l l1 ∧ Steps stepL live l1 l' ∧
      stepR r r1 ∧ Steps stepR live r1 r' ∧ Inv l' r'

theorem JointProgress.flip {stepL stepR : S → S → Prop} {live : S → Prop}
    {Inv : S → S → Prop} (forward : JointProgress stepL stepR live Inv)
    (domain : ∀ l r, Inv l r → (live l ↔ live r)) :
    JointProgress stepR stepL live (fun r l => Inv l r) := by
  intro r l h active
  obtain ⟨l1, l', r1, r', sl, pl, sr, pr, related⟩ :=
    forward l r h ((domain l r h).mpr active)
  exact ⟨r1, r', l1, l', sr, pr, sl, pl, related⟩

/-- Prefix matching derived using the same deterministic prefix composition
as the replacement framework, with the matching boundary anchored to a
reachable state of the other machine. -/
theorem match_trace_prefix {stepL stepR : S → S → Prop} {live : S → Prop}
    {Inv : S → S → Prop} {trace : S → List A}
    (det : Det stepL live) (segments : JointProgress stepL stepR live Inv)
    (domain : ∀ l r, Inv l r → (live l ↔ live r))
    (agree : ∀ l r, Inv l r → trace l = trace r)
    (monotone : ∀ u v, stepL u v → TracePrefix (trace u) (trace v))
    {l r events} (initial : Inv l r) (h : Prefixes stepL live trace l events) :
    Prefixes stepR live trace r events := by
  obtain ⟨u, path, seen⟩ := h
  let anchored := fun q p => Inv p q ∧ Steps stepR live r q
  have advance : ∀ q p, anchored q p → live p →
      ∃ q' p' p1, stepL p p1 ∧ Steps stepL live p1 p' ∧ anchored q' p' := by
    intro q p h active
    obtain ⟨p1, p', q1, q', sp, pp, sq, pq, pin⟩ := segments p q h.1 active
    exact ⟨q', p', p1, sp, pp, pin,
      h.2.trans (.step ((domain p q h.1).mp active) sq pq)⟩
  obtain ⟨q, p, inv, rest⟩ := prefix_of_segs' det advance
    (show anchored r l from ⟨initial, .refl _⟩) path
  have observed := seen.trans (trace_steps monotone rest)
  exact ⟨q, inv.2, (agree _ _ inv.1) ▸ observed⟩

/-- Final results in both directions, all observable trace prefixes, and
divergence in both directions, for one matched pair of resolved machines. -/
structure ObservableEquiv (stepL stepR : S → S → Prop) (live : S → Prop)
    (trace : S → List A) (obs : S → S → Prop) (l r : S) : Prop where
  leftResult : ∀ f, Run stepL live l f → ∃ g, Run stepR live r g ∧ obs f g
  rightResult : ∀ g, Run stepR live r g → ∃ f, Run stepL live l f ∧ obs f g
  prefixes : ∀ events, Prefixes stepL live trace l events ↔ Prefixes stepR live trace r events
  infinite : Diverges stepL live l ↔ Diverges stepR live r

theorem observable_of_segments {stepL stepR : S → S → Prop} {live : S → Prop}
    {Inv obs : S → S → Prop} {trace : S → List A}
    (lr : RelSim stepL stepR live live Inv obs)
    (rl : RelSim stepR stepL live live (fun r l => Inv l r) (fun r l => obs l r))
    (segments : JointProgress stepL stepR live Inv)
    (detL : Det stepL live) (detR : Det stepR live)
    (progL : ∀ s, live s → ∃ t, stepL s t)
    (progR : ∀ s, live s → ∃ t, stepR s t)
    (traceInv : ∀ l r, Inv l r → trace l = trace r)
    (traceL : ∀ s t, stepL s t → TracePrefix (trace s) (trace t))
    (traceR : ∀ s t, stepR s t → TracePrefix (trace s) (trace t))
    {l r} (initial : Inv l r) : ObservableEquiv stepL stepR live trace obs l r := by
  refine ⟨fun _ run => lr.match_finished_run initial run,
    fun _ run => rl.match_finished_run initial run, ?_, ?_⟩
  · intro events
    exact ⟨match_trace_prefix detL segments lr.dom traceInv traceL initial,
      match_trace_prefix detR (segments.flip lr.dom) rl.dom
        (fun r l rel => (traceInv l r rel).symm) traceR initial⟩
  · constructor
    · intro left
      apply diverges_of_not_exec progR
      intro rightTotal
      obtain ⟨g, run, _⟩ := (rl.condTotalRefine detL initial rightTotal).run
      exact left.not_exec (run.exec detL trivial)
    · intro right
      apply diverges_of_not_exec progL
      intro leftTotal
      obtain ⟨f, run, _⟩ := (lr.condTotalRefine detR initial leftTotal).run
      exact right.not_exec (run.exec detR trivial)

#print axioms observable_of_segments
end NoCompiler.Core
