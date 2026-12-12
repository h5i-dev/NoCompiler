import NoCompiler.Deployment.Linux.Observable
import NoCompiler.Rel.Replacement.Composition.OffsetMemory
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux
open NoCompiler.Rel

/-- Process termination and the events emitted at the process boundary.
The simulation invariant can relate internal memory at different addresses. -/
def Execution.external {OS : Type} (l r : Execution OS) : Prop :=
  l.stop = r.stop ∧ l.trace = r.trace

theorem Execution.observe_external {OS : Type} {visible : Word → Prop} {l r : Execution OS}
    (agree : Execution.observe visible l r) : Execution.external l r :=
  ⟨agree.1, agree.2.1⟩

/-- Reuse a verified memory-observing simulation at the process boundary.
Trace-prefix and divergence guarantees carry over without further hypotheses. -/
theorem externalEquiv_of_observe {OS : Type} {stepL stepR : Execution OS → Execution OS → Prop}
    {visible : Word → Prop} {l r : Execution OS}
    (equiv : Core.ObservableEquiv stepL stepR Execution.running Execution.trace
      (Execution.observe visible) l r) :
    Core.ObservableEquiv stepL stepR Execution.running Execution.trace Execution.external l r := by
  refine ⟨?_, ?_, equiv.prefixes, equiv.infinite⟩
  · intro u run
    obtain ⟨v, steps, observation⟩ := equiv.leftResult u run
    exact ⟨v, steps, Execution.observe_external (visible := visible) observation⟩
  · intro v run
    obtain ⟨u, steps, observation⟩ := equiv.rightResult v run
    exact ⟨u, steps, Execution.observe_external (visible := visible) observation⟩

/-- Compose local process rules whose terminal obligation is external
observation. The cutpoint invariant can use any address correspondence. -/
theorem externalEquiv_of_rules {OS : Type} {left right : Config OS → Result OS → Prop}
    {Inv : Execution OS → Execution OS → Prop}
    (dom : ∀ l r, Inv l r → (l.running ↔ r.running))
    (final : ∀ l r, Inv l r → ¬ l.running → Execution.external l r)
    (trace : ∀ l r, Inv l r → l.trace = r.trace)
    (rule : ∀ l r, Inv l r → l.running → BoundaryRule left right Inv l r)
    (detL : ∀ c a b, left c a → left c b → a = b)
    (detR : ∀ c a b, right c a → right c b → a = b)
    (traceL : ∀ c t, left c (.next t) → Core.TracePrefix c.cpu.integer.trace t.cpu.integer.trace)
    (traceR : ∀ c t, right c (.next t) → Core.TracePrefix c.cpu.integer.trace t.cpu.integer.trace)
    {l r : Config OS} (entry : Inv (.current l) (.current r)) :
    Core.ObservableEquiv (Execution.step left) (Execution.step right)
      Execution.running Execution.trace Execution.external (.current l) (.current r) := by
  have certificate : ProcessCertificate left right (fun _ => False) Inv :=
    ProcessCertificate.ofRules dom (fun a b h endL =>
      ⟨(final a b h endL).1, (final a b h endL).2, fun _ impossible => impossible.elim⟩)
      trace rule
  exact externalEquiv_of_observe (certificate.sound detL detR traceL traceR entry)

/-- A syscall can read the same payload from two different address ranges.
The file descriptor is compared as the kernel's 32-bit argument. -/
theorem write_event_of_offsets
    {baseL baseR fdL fdR : Word} {size offset count : Nat} {memL memR : Word → Byte}
    (agree : OffsetAgreement baseL baseR size memL memR)
    (fits : offset + count ≤ size) (fd : fdL &&& 0xffffffff#64 = fdR &&& 0xffffffff#64) :
    Event.write (fdL &&& 0xffffffff#64) (readBytes memL (baseL + BitVec.ofNat 64 offset) count) =
      Event.write (fdR &&& 0xffffffff#64) (readBytes memR (baseR + BitVec.ofNat 64 offset) count) := by
  rw [fd]
  apply congrArg (Event.write (fdR &&& 0xffffffff#64))
  induction count generalizing offset with
  | zero => rfl
  | succ n ih =>
    have head := agree offset (by omega)
    have tail := ih (offset := offset + 1) (by omega)
    simp only [BitVec.ofNat_add] at tail
    simp only [readBytes, head, BitVec.add_assoc]
    exact congrArg (List.cons (memR (baseR + BitVec.ofNat 64 offset))) tail

/-- For resolved deterministic machines, two verified complete runs
suffice to establish the external observation, including all prefixes. -/
theorem externalEquiv_of_runs {OS : Type} {stepL stepR : Execution OS → Execution OS → Prop}
    {l r u v : Execution OS}
    (detL : Core.Det stepL Execution.running) (detR : Core.Det stepR Execution.running)
    (traceL : ∀ a b, stepL a b → Core.TracePrefix a.trace b.trace)
    (traceR : ∀ a b, stepR a b → Core.TracePrefix a.trace b.trace)
    (left : Core.Run stepL Execution.running l u)
    (right : Core.Run stepR Execution.running r v)
    (observed : Execution.external u v) :
    Core.ObservableEquiv stepL stepR Execution.running Execution.trace Execution.external l r := by
  have replayPrefix {step : Execution OS → Execution OS → Prop} {s t : Execution OS}
      (det : Core.Det step Execution.running)
      (mono : ∀ a b, step a b → Core.TracePrefix a.trace b.trace)
      (run : Core.Run step Execution.running s t) (events : List Event) :
      Core.Prefixes step Execution.running Execution.trace s events ↔
        Core.TracePrefix events t.trace := by
    constructor
    · rintro ⟨endState, path, seen⟩
      suffices Core.TracePrefix endState.trace t.trace from seen.trans this
      clear seen
      induction path with
      | refl =>
        induction run with
        | done _ => exact ⟨[], by simp⟩
        | step _ edge _ ih => exact (mono _ _ edge).trans ih
      | step running edge _ ih =>
        cases run with
        | done stopped => exact (stopped running).elim
        | step _ other rest =>
          exact ih (det _ _ _ running other edge ▸ rest)
    · intro seen
      have steps : Core.Steps step Execution.running s t := by
        clear seen
        induction run with
        | done _ => exact .refl _
        | step live edge _ ih => exact .step live edge ih
      exact ⟨t, steps, seen⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f run
    exact ⟨v, right, Core.Run.det detL left run ▸ observed⟩
  · intro g run
    exact ⟨u, left, Core.Run.det detR right run ▸ observed⟩
  · intro events
    rw [replayPrefix detL traceL left, replayPrefix detR traceR right, observed.2]
  · exact ⟨fun inf => (inf.not_exec (left.exec detL trivial)).elim,
      fun inf => (inf.not_exec (right.exec detR trivial)).elim⟩

/-- A deterministic process with a checked normal exit has neither missing
nor unsupported steps on its reachable live prefixes. Its fault-freedom
proof uses the same unique-run argument. -/
theorem coverage_and_faultFree_of_exit {OS : Type} {machine : Config OS → Result OS → Prop}
    {initial : Config OS} {finish : Execution OS} {status : Word}
    (det : Core.Det (Execution.step machine) Execution.running)
    (run : Core.Run (Execution.step machine) Execution.running (.current initial) finish)
    (exited : finish.stop = some (.exit status))
    (active : ∀ c out, machine c out → c.cpu.integer.exit = none) :
    Covered machine initial ∧ FaultFree machine initial := by
  have lift {u v : Config OS}
      (path : Core.Steps (Next machine) (fun c => c.cpu.integer.exit = none) u v) :
      Core.Steps (Execution.step machine) Execution.running (.current u) (.current v) := by
    induction path with
    | refl => exact .refl _
    | step live edge _ rest => exact .step live (.take live edge) rest
  have prepend {u v w : Execution OS}
      (path : Core.Steps (Execution.step machine) Execution.running u v)
      (tail : Core.Run (Execution.step machine) Execution.running v w) :
      Core.Run (Execution.step machine) Execution.running u w := by
    induction path with
    | refl => exact tail
    | step live edge _ ih => exact .step live edge (ih tail)
  have impossible {c : Config OS}
      (path : Core.Steps (Next machine) (fun c => c.cpu.integer.exit = none) initial c)
      {why : Stop} (live : c.cpu.integer.exit = none) (bad : why ≠ .exit status)
      (edge : Execution.step machine (.current c) (.stopped c why)) : False := by
    have other := prepend (lift path) (.step live edge (.done id))
    have same := Core.Run.det det run other
    exact bad (Option.some.inj ((congrArg Execution.stop same).symm.trans exited))
  constructor
  · intro c path live
    refine ⟨Classical.byContradiction (fun absent => impossible path live (by intro h; cases h) (.stuck live absent)), ?_⟩
    intro n edge
    exact impossible path live (by intro h; cases h) (.take live edge)
  · intro c path edge
    exact impossible path (active _ _ edge) (by intro h; cases h) (.take (active _ _ edge) edge)

end NoCompiler.Deployment.Linux

#print axioms NoCompiler.Deployment.Linux.externalEquiv_of_runs
#print axioms NoCompiler.Deployment.Linux.externalEquiv_of_rules
