import NoCompiler.Deployment.Linux.Process
import NoCompiler.Core.ObservableComposition
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Observable process composition. The transition system records a missing
successor as stuck and carries each explicit failure as a terminal state.
A pair of OS response resolvers may be deterministic individually, but
the replacement theorem can quantify over all paired admissible resolvers. -/
namespace NoCompiler.Deployment.Linux
open NoCompiler.Rel
open NoCompiler

inductive Stop where
  | exit (status : Word)
  | unsupported (number : Word)
  | fault
  | stuck
  deriving DecidableEq

inductive Execution (OS : Type) where
  | current (config : Config OS)
  | stopped (config : Config OS) (reason : Stop)

def Execution.config {OS : Type} : Execution OS → Config OS
  | .current c | .stopped c _ => c

def Execution.running {OS : Type} : Execution OS → Prop
  | .current c => c.cpu.integer.exit = none
  | .stopped .. => False

def Execution.stop {OS : Type} : Execution OS → Option Stop
  | .current c => c.cpu.integer.exit.map .exit
  | .stopped _ reason => some reason

def Execution.trace {OS : Type} (s : Execution OS) : List Event := s.config.cpu.integer.trace

def Execution.observe {OS : Type} (visible : Word → Prop) (l r : Execution OS) : Prop :=
  l.stop = r.stop ∧ l.trace = r.trace ∧
    ∀ a, visible a → l.config.cpu.integer.mem a = r.config.cpu.integer.mem a

def Execution.follow {OS : Type} (c : Config OS) : Result OS → Execution OS
  | .next t => .current t
  | .unsupported n => .stopped c (.unsupported n)
  | .fault => .stopped c .fault

inductive Execution.step {OS : Type} (machine : Config OS → Result OS → Prop) :
    Execution OS → Execution OS → Prop where
  | take {c out} (live : c.cpu.integer.exit = none) (edge : machine c out) :
      step machine (.current c) (follow c out)
  | stuck {c} (live : c.cpu.integer.exit = none) (missing : ¬ ∃ out, machine c out) :
      step machine (.current c) (.stopped c .stuck)

theorem Execution.progress {OS : Type} (machine : Config OS → Result OS → Prop)
    (s : Execution OS) (live : s.running) : ∃ t, Execution.step machine s t := by
  classical
  cases s with
  | current c =>
    by_cases possible : ∃ out, machine c out
    · obtain ⟨out, edge⟩ := possible
      exact ⟨_, .take live edge⟩
    · exact ⟨_, .stuck live possible⟩
  | stopped => exact live.elim

theorem Execution.step_det {OS : Type} {machine : Config OS → Result OS → Prop}
    (unique : ∀ c a b, machine c a → machine c b → a = b) :
    Core.Det (Execution.step machine) Execution.running := by
  intro s a b _ ha hb
  cases ha with
  | take live ma =>
    cases hb with
    | take _ mb => exact congrArg _ (unique _ _ _ ma mb)
    | stuck _ absent => exact (absent ⟨_, ma⟩).elim
  | stuck live absent =>
    cases hb with
    | take _ mb => exact (absent ⟨_, mb⟩).elim
    | stuck => rfl

/-- Coverage and fault freedom exclude the exceptional terminal states
on every reachable prefix. This is a separate theorem from equivalence,
and its assumptions cannot be obtained by removing outcomes. -/
theorem Execution.covered_prefix {OS : Type} {machine : Config OS → Result OS → Prop}
    {initial : Config OS} (coverage : Covered machine initial) (safe : FaultFree machine initial)
    {finish : Execution OS}
    (path : Core.Steps (Execution.step machine) Execution.running (.current initial) finish) :
    ∃ c, finish = .current c ∧ Core.Steps (Next machine)
      (fun s => s.cpu.integer.exit = none) initial c := by
  have advance {s t : Execution OS}
      (steps : Core.Steps (Execution.step machine) Execution.running s t) :
      ∀ c, s = .current c →
        Core.Steps (Next machine) (fun s => s.cpu.integer.exit = none) initial c →
        ∃ endConfig, t = .current endConfig ∧
          Core.Steps (Next machine) (fun s => s.cpu.integer.exit = none) initial endConfig := by
    induction steps with
    | refl => exact fun c same reached => ⟨c, same, reached⟩
    | step active first _ ih =>
      intro c same reached
      subst same
      cases first with
      | stuck live missing => exact (missing (coverage c reached live).1).elim
      | @take c out live edge =>
        cases out with
        | next d => exact ih d rfl (reached.trans (.step live edge (.refl _)))
        | unsupported n => exact ((coverage c reached live).2 n edge).elim
        | fault => exact (safe c reached edge).elim
  exact advance path initial rfl (.refl _)

/-- SYSCALL observations are projected at each return or exit. The only
other outcome classes retain the trace already visible at the call. -/
theorem outcome_trace {OS : Type} (s : Config OS) (o : Outcome OS) :
    Core.TracePrefix s.cpu.integer.trace (Execution.follow s (applyOutcome s o)).trace := by
  cases o with
  | returned _ _ ev => exact ⟨ev, rfl⟩
  | exited _ status ev => exact ⟨ev ++ [.exit status], by simp [Execution.trace, Execution.follow,
      Execution.config, applyOutcome, List.append_assoc]⟩
  | unsupported | fault => exact ⟨[], by simp [Execution.trace, Execution.follow, Execution.config, applyOutcome]⟩

theorem Execution.trace_mono {OS : Type} {machine : Config OS → Result OS → Prop}
    (extend : ∀ c t, machine c (.next t) →
      Core.TracePrefix c.cpu.integer.trace t.cpu.integer.trace)
    {s t : Execution OS} (path : step machine s t) : Core.TracePrefix s.trace t.trace := by
  cases path with
  | take _ edge =>
    rename_i out _
    cases out with
    | next => exact extend _ _ edge
    | unsupported | fault => exact ⟨[], by simp [trace, config, follow]⟩
  | stuck => exact ⟨[], by simp [trace, config]⟩

/-- Same concrete instruction, same permissions and same OS response relation.
Only the fetched word needs checking at this point. -/
theorem shared_fetch_step {OS : Type} {L R : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → Outcome OS → Prop} {c : Config OS}
    (fetch : L.fetch c.cpu.integer.pc = R.fetch c.cpu.integer.pc) (out : Result OS) :
    Step L perm canFetch syscall c out ↔ Step R perm canFetch syscall c out := by
  have forward {a b : NoCompiler.ISA.RV64.Mixed.Image}
      (same : a.fetch c.cpu.integer.pc = b.fetch c.cpu.integer.pc)
      (step : Step a perm canFetch syscall c out) : Step b perm canFetch syscall c out := by
    cases step with
    | hardware f exe d supported hw =>
      exact .hardware (same ▸ f) exe d supported ((NoCompiler.ISA.RV64.Mixed.step_iff_of_same_fetch same).mp hw)
    | syscall f exe live allowed => exact .syscall (same ▸ f) exe live allowed
  exact ⟨forward fetch, forward fetch.symm⟩

theorem Execution.step_congr {OS : Type} {L R : Config OS → Result OS → Prop}
    (same : ∀ c, c.cpu.integer.exit = none → ∀ out, L c out ↔ R c out)
    (s t : Execution OS) : Execution.step L s t ↔ Execution.step R s t := by
  have forward (a b : Config OS → Result OS → Prop)
      (agree : ∀ c, c.cpu.integer.exit = none → ∀ out, a c out ↔ b c out)
      (h : Execution.step a s t) : Execution.step b s t := by
    cases h with
    | take live edge => exact .take live ((agree _ live _).mp edge)
    | stuck live absent => exact .stuck live fun ⟨out, edge⟩ => absent ⟨out, (agree _ live out).mpr edge⟩
  exact ⟨forward L R same, forward R L (fun c live out => (same c live out).symm)⟩

/-- Resolve OS choices without changing the relation of admissible answers.
Coverage of a resolver and quantification over matched resolvers are
obligations of the deployment theorem. -/
def Resolved {OS : Type} (admitted : OS → State → Outcome OS → Prop)
    (select : OS → State → Outcome OS) (os : OS) (s : State) (out : Outcome OS) : Prop :=
  out = select os s ∧ admitted os s out

theorem Resolved.unique {OS : Type} {admitted : OS → State → Outcome OS → Prop}
    {select : OS → State → Outcome OS} {os s a b}
    (left : Resolved admitted select os s a) (right : Resolved admitted select os s b) : a = b :=
  left.1.trans right.1.symm

theorem resolved_step_det {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {admitted : OS → State → Outcome OS → Prop} {select : OS → State → Outcome OS}
    {c : Config OS} {a b : Result OS}
    (left : Step img perm canFetch (Resolved admitted select) c a)
    (right : Step img perm canFetch (Resolved admitted select) c b) : a = b := by
  cases left with
  | hardware _ _ _ _ left =>
    cases right with
    | hardware _ _ _ _ right => cases left.deterministic right; rfl
    | syscall fetch _ _ _ => exact (left.notSyscall fetch).elim
  | syscall fetch _ _ left =>
    cases right with
    | hardware _ _ _ _ right => exact (right.notSyscall fetch).elim
    | syscall _ _ _ right => exact congrArg _ (Resolved.unique left right)

private theorem exec_trace_int {i : Instr} {s t : State} {w : NoCompiler.ISA.RV64.Mixed.Width}
    (run : NoCompiler.ISA.RV64.Mixed.execInteger w i s = some t) : t.trace = s.trace := by
  cases i <;> simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, Option.map_some,
    Option.map_none] at run
  all_goals repeat' (first | contradiction | split at run)
  all_goals first
    | simpa only [NoCompiler.ISA.RV64.State.setPc_trace, NoCompiler.ISA.RV64.State.setReg_trace, NoCompiler.ISA.RV64.State.setMem_trace] using (congrArg NoCompiler.ISA.RV64.State.trace (Option.some.inj run)).symm
    | simpa only [NoCompiler.ISA.RV64.State.setPc_trace, NoCompiler.ISA.RV64.State.setReg_trace, NoCompiler.ISA.RV64.State.setMem_trace] using (congrArg NoCompiler.ISA.RV64.State.trace run).symm
  all_goals subst t <;> simp

theorem hardware_trace {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (safety : NoCompiler.ISA.RV64.Mixed.Step img P s t) : t.integer.trace = s.integer.trace := by
  cases safety with
  | @exec raw op fetch decoded live allowed effect =>
    cases op with
    | integer i =>
      obtain ⟨u, run, shape⟩ := Option.map_eq_some_iff.mp effect
      cases shape
      exact exec_trace_int run
    | _ =>
      simp only [NoCompiler.ISA.RV64.Mixed.exec] at effect
      all_goals repeat' (first | contradiction | split at effect)
      all_goals simp only [Option.some.injEq] at effect
      all_goals subst t <;> simp

theorem step_trace {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → Outcome OS → Prop} {c t : Config OS}
    (run : Step img perm canFetch syscall c (.next t)) :
    Core.TracePrefix c.cpu.integer.trace t.cpu.integer.trace := by
  generalize shape : Result.next t = out at run
  cases run with
  | hardware _ _ _ _ hw =>
    cases shape
    exact ⟨[], by rw [hardware_trace hw, List.append_nil]⟩
  | @syscall out _ _ _ h =>
    have result := outcome_trace c out
    rw [← shape] at result
    exact result

/-- Obligations supplied by an exact-image replacement certificate. In
particular, balanced progress is stronger than matching finished runs. -/
structure ProcessCertificate {OS : Type} (left right : Config OS → Result OS → Prop)
    (visible : Word → Prop) (Inv : Execution OS → Execution OS → Prop) : Prop where
  forward : Core.RelSim (Execution.step left) (Execution.step right)
    Execution.running Execution.running Inv (Execution.observe visible)
  backward : Core.RelSim (Execution.step right) (Execution.step left)
    Execution.running Execution.running (fun r l => Inv l r) (fun r l => Execution.observe visible l r)
  advance : Core.JointProgress (Execution.step left) (Execution.step right) Execution.running Inv
  trace : ∀ l r, Inv l r → l.trace = r.trace

/-- A checked rule at one related running pair. Each side may run a
different number of instructions before returning to the invariant. -/
structure BoundaryRule {OS : Type} (left right : Config OS → Result OS → Prop)
    (Inv : Execution OS → Execution OS → Prop) (l r : Execution OS) : Prop where
  leftSegment : ∃ DL DR : Execution OS → Prop, DL l ∧
    (∀ x, DL x → x.running) ∧ (∀ x, DR x → x.running) ∧
    ∀ l', Core.Run (Execution.step left) DL l l' →
      ∃ r', Core.Run (Execution.step right) DR r r' ∧ Inv l' r'
  rightSegment : ∃ DR DL : Execution OS → Prop, DR r ∧
    (∀ x, DR x → x.running) ∧ (∀ x, DL x → x.running) ∧
    ∀ r', Core.Run (Execution.step right) DR r r' →
      ∃ l', Core.Run (Execution.step left) DL l l' ∧ Inv l' r'
  advances : ∃ l1 l' r1 r', Execution.step left l l1 ∧
    Core.Steps (Execution.step left) Execution.running l1 l' ∧
    Execution.step right r r1 ∧ Core.Steps (Execution.step right) Execution.running r1 r' ∧
    Inv l' r'

/-- Lift a checked hardware instruction into a process whose permissions
cover that instruction. Fetch and decode are checked against the actual
image, so the rise from a top-permission proof cannot bypass page checks. -/
theorem lift_hardware {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → Outcome OS → Prop}
    {c : Config OS} {t : NoCompiler.ISA.RV64.Mixed.State} {raw op}
    (hw : NoCompiler.ISA.RV64.Mixed.Step img Perm.top c.cpu t)
    (fetch : img.fetch c.cpu.integer.pc = some raw) (exe : canFetch c.os c.cpu.integer.pc raw.1)
    (decode : NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op)
    (supported : ∀ word, op ≠ .unmodeled word)
    (access : NoCompiler.ISA.RV64.Mixed.Allowed (perm c.os) op c.cpu) :
    Step img perm canFetch syscall c (.next ⟨t, c.os⟩) := by
  cases hw with
  | @exec raw' op' fetched decoded live _ run =>
    have eq := Option.some.inj (fetched.symm.trans fetch)
    subst raw'
    have eq := Option.some.inj (decoded.symm.trans decode)
    subst op'
    exact .hardware fetch exe decode supported (.exec fetch decode live access run)

/-- Lift bound fixed-width replay to the Linux process once the actual VM
permits the fetched instruction and its data accesses. Neither the OS
state nor the floating-point state changes on this hardware step. -/
theorem lift_bound_step {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image} {code : Code}
    {perm : OS → Perm} {canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → Outcome OS → Prop}
    {c : Config OS} {next : State} (bound : NoCompiler.Deployment.RV64.bindB img code = true)
    (st : NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code c.cpu.integer next)
    (exe : canFetch c.os c.cpu.integer.pc .ordinary)
    (access : ∀ i, code.instr c.cpu.integer.pc = some i →
      NoCompiler.ISA.RV64.Mixed.Allowed (perm c.os) (.integer i) c.cpu) :
    Execution.step (Step img perm canFetch syscall) (.current c)
      (.current {c with cpu := {c.cpu with integer := next}}) := by
  have hardware := NoCompiler.Deployment.RV64.step_lift bound st c.cpu
  cases st with
  | exec live decoded _ _ =>
    obtain ⟨_, fetch, decode, _⟩ := NoCompiler.Deployment.RV64.bind_sound bound decoded
    exact .take live (lift_hardware hardware fetch exe decode
      (fun _ h => by cases h) (access _ decoded))
  | sys _ decoded _ _ =>
    obtain ⟨_, _, _, impossible⟩ := NoCompiler.Deployment.RV64.bind_sound bound decoded
    exact (impossible rfl).elim

/-- VM obligations for a fixed-width replay domain. Only reachable sources
of actual replay steps require access. A fault remains a process outcome
when a caller cannot establish these obligations. -/
def ReplayAccess {OS : Type} (code : Code) (domain : Dom) (perm : OS → Perm)
    (canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop) (c : Config OS) : Prop :=
  ∀ s t, Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) c.cpu.integer s →
    inDom domain s → NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code s t →
    canFetch c.os s.pc .ordinary ∧
    ∀ i, code.instr s.pc = some i →
      NoCompiler.ISA.RV64.Mixed.Allowed (perm c.os) (.integer i) {c.cpu with integer := s}

theorem lift_bound_steps {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image} {code : Code} {domain : Dom}
    {perm : OS → Perm} {canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → Outcome OS → Prop}
    {c : Config OS} {u : State} (bound : NoCompiler.Deployment.RV64.bindB img code = true)
    (steps : Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) c.cpu.integer u)
    (access : ReplayAccess code domain perm canFetch c) :
    Core.Steps (Execution.step (Step img perm canFetch syscall)) Execution.running
      (.current c) (.current {c with cpu := {c.cpu with integer := u}}) := by
  let atState := fun s : State => {c with cpu := {c.cpu with integer := s}}
  have go {s t : State}
      (segment : Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) s t) :
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) c.cpu.integer s →
      Core.Steps (Execution.step (Step img perm canFetch syscall)) Execution.running
        (.current (atState s)) (.current (atState t)) := by
    induction segment with
    | refl => exact fun _ => .refl _
    | step live first _ ih =>
      intro reached
      obtain ⟨exe, allowed⟩ := access _ _ reached live first
      exact .step live.2 (lift_bound_step bound first exe allowed)
        (ih (reached.trans (.step live first (.refl _))))
  exact go steps (.refl _)

private theorem reach_endpoint {S : Type} {step : S → S → Prop} {live : S → Prop}
    (det : Core.Det step live) {s t : S} (path : Core.Steps step live s t) :
    Core.Reach step live (· = t) s := by
  induction path with
  | refl => exact .done rfl
  | step live first rest ih =>
    exact .step live ⟨_, first⟩ (fun u hs => det _ _ _ live first hs ▸ ih)

/-- Turn paired, checked finite chunks into a local rule. Determinism
makes each chosen path authoritative under the resolved environment.
The inequalities guarantee a strict entry into each segment domain. -/
theorem BoundaryRule.ofChunks {OS : Type} {left right : Config OS → Result OS → Prop}
    {Inv : Execution OS → Execution OS → Prop} {l r l1 r1 l' r' : Execution OS}
    (detL : Core.Det (Execution.step left) Execution.running)
    (detR : Core.Det (Execution.step right) Execution.running)
    (liveL : l.running) (liveR : r.running)
    (firstL : Execution.step left l l1)
    (restL : Core.Steps (Execution.step left) Execution.running l1 l')
    (firstR : Execution.step right r r1)
    (restR : Core.Steps (Execution.step right) Execution.running r1 r')
    (distinctL : l ≠ l') (distinctR : r ≠ r') (related : Inv l' r') :
    BoundaryRule left right Inv l r := by
  have lReach := reach_endpoint detL (.step liveL firstL restL)
  have rReach := reach_endpoint detR (.step liveR firstR restR)
  have lRun := Core.Before.run_exists lReach
  have rRun := Core.Before.run_exists rReach
  let DL := Core.Before (Execution.step left) Execution.running l'
  let DR := Core.Before (Execution.step right) Execution.running r'
  refine ⟨⟨DL, DR, ⟨lReach, distinctL⟩,
    fun _ => Core.Before.inD, fun _ => Core.Before.inD, ?_⟩,
    ⟨DR, DL, ⟨rReach, distinctR⟩,
    fun _ => Core.Before.inD, fun _ => Core.Before.inD, ?_⟩,
    l1, l', r1, r', firstL, restL, firstR, restR, related⟩
  · intro fin run
    have same := Core.Before.run_end run lReach
    exact ⟨r', rRun, same ▸ related⟩
  · intro fin run
    have same := Core.Before.run_end run rReach
    exact ⟨l', lRun, same ▸ related⟩

/-- A full permitted path can supply a boundary without exposing its first
instruction. Distinct endpoints ensure that both paths take a step. -/
theorem BoundaryRule.ofPaths {OS : Type} {left right : Config OS → Result OS → Prop}
    {Inv : Execution OS → Execution OS → Prop} {l r l' r' : Execution OS}
    (detL : Core.Det (Execution.step left) Execution.running)
    (detR : Core.Det (Execution.step right) Execution.running)
    (leftPath : Core.Steps (Execution.step left) Execution.running l l')
    (rightPath : Core.Steps (Execution.step right) Execution.running r r')
    (distinctL : l ≠ l') (distinctR : r ≠ r') (related : Inv l' r') :
    BoundaryRule left right Inv l r := by
  cases leftPath with
  | refl => exact (distinctL rfl).elim
  | step liveL firstL restL =>
    cases rightPath with
    | refl => exact (distinctR rfl).elim
    | step liveR firstR restR =>
      exact ofChunks detL detR liveL liveR firstL restL firstR restR distinctL distinctR related

/-- Every projected syscall outcome advances the PC or stops the process.
This excludes a zero-length boundary for an admitted kernel answer. -/
theorem syscall_changes {OS : Type} {c : Config OS} (live : c.cpu.integer.exit = none)
    (out : Outcome OS) : Execution.current c ≠ Execution.follow c (applyOutcome c out) := by
  intro same
  cases out with
  | unsupported | fault => cases same
  | exited _ status _ =>
    have exit := congrArg (fun s : Execution OS => s.config.cpu.integer.exit) same
    change c.cpu.integer.exit = some status at exit
    rw [live] at exit
    contradiction
  | returned _ _ _ =>
    have pc := congrArg (fun s : Execution OS => s.config.cpu.integer.pc) same
    change c.cpu.integer.pc = c.cpu.integer.pc + 4 at pc
    bv_omega

/-- Apply a matched pair of kernel outcomes at an exact shared ecall.
The caller proves the relation on the two projected successor states,
including any permission delta and observable writes. -/
theorem syscall_rule {OS : Type} {imgL imgR : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {admitted : OS → State → Outcome OS → Prop} {selectL selectR : OS → State → Outcome OS}
    {Inv : Execution OS → Execution OS → Prop} {l r : Config OS} {outL outR : Outcome OS}
    (fetchL : imgL.fetch l.cpu.integer.pc = some (.ordinary, 0x73))
    (fetchR : imgR.fetch r.cpu.integer.pc = some (.ordinary, 0x73))
    (execL : canFetch l.os l.cpu.integer.pc .ordinary) (execR : canFetch r.os r.cpu.integer.pc .ordinary)
    (liveL : l.cpu.integer.exit = none) (liveR : r.cpu.integer.exit = none)
    (chooseL : Resolved admitted selectL l.os l.cpu.integer outL)
    (chooseR : Resolved admitted selectR r.os r.cpu.integer outR)
    (related : Inv (Execution.follow l (applyOutcome l outL))
      (Execution.follow r (applyOutcome r outR))) :
    BoundaryRule (Step imgL perm canFetch (Resolved admitted selectL))
      (Step imgR perm canFetch (Resolved admitted selectR)) Inv (.current l) (.current r) := by
  exact BoundaryRule.ofChunks (Execution.step_det (fun _ _ _ => resolved_step_det))
    (Execution.step_det (fun _ _ _ => resolved_step_det)) liveL liveR
    (.take liveL (.syscall fetchL execL liveL chooseL)) (.refl _)
    (.take liveR (.syscall fetchR execR liveR chooseR)) (.refl _)
    (syscall_changes liveL outL) (syscall_changes liveR outR) related

theorem ProcessCertificate.ofRules {OS : Type} {left right : Config OS → Result OS → Prop}
    {visible : Word → Prop} {Inv : Execution OS → Execution OS → Prop}
    (dom : ∀ l r, Inv l r → (l.running ↔ r.running))
    (final : ∀ l r, Inv l r → ¬ l.running → Execution.observe visible l r)
    (trace : ∀ l r, Inv l r → l.trace = r.trace)
    (rule : ∀ l r, Inv l r → l.running → BoundaryRule left right Inv l r) :
    ProcessCertificate left right visible Inv where
  forward := ⟨dom, final, fun l r h live => (rule l r h live).leftSegment⟩
  backward := ⟨fun r l h => (dom l r h).symm,
    fun r l h endR => final l r h (fun live => endR ((dom l r h).mp live)),
    fun r l h live => (rule l r h ((dom l r h).mpr live)).rightSegment⟩
  advance := fun l r h live => (rule l r h live).advances
  trace := trace

theorem ProcessCertificate.sound {OS : Type} {left right : Config OS → Result OS → Prop}
    {visible : Word → Prop} {Inv : Execution OS → Execution OS → Prop}
    (certificate : ProcessCertificate left right visible Inv)
    (detL : ∀ c a b, left c a → left c b → a = b)
    (detR : ∀ c a b, right c a → right c b → a = b)
    (traceL : ∀ c t, left c (.next t) → Core.TracePrefix c.cpu.integer.trace t.cpu.integer.trace)
    (traceR : ∀ c t, right c (.next t) → Core.TracePrefix c.cpu.integer.trace t.cpu.integer.trace)
    {l r : Config OS} (entry : Inv (.current l) (.current r)) :
    Core.ObservableEquiv (Execution.step left) (Execution.step right) Execution.running Execution.trace
      (Execution.observe visible) (.current l) (.current r) :=
  Core.observable_of_segments certificate.forward certificate.backward certificate.advance
    (Execution.step_det detL) (Execution.step_det detR) (Execution.progress left) (Execution.progress right)
    certificate.trace (fun _ _ => Execution.trace_mono traceL) (fun _ _ => Execution.trace_mono traceR) entry

theorem ProcessCertificate.ofShared {OS : Type} {L R : Config OS → Result OS → Prop}
    (visible : Word → Prop)
    (same : ∀ c, c.cpu.integer.exit = none → ∀ out, L c out ↔ R c out) :
    ProcessCertificate L R visible Eq := by
  have eq := Execution.step_congr same
  have refl (s : Execution OS) : Execution.observe visible s s := ⟨rfl, rfl, fun _ _ => rfl⟩
  have forward : Core.RelSim (Execution.step L) (Execution.step R) Execution.running
      Execution.running Eq Eq := Core.RelSim.ofShared (fun _ => Iff.rfl) (fun s _ t => eq s t)
  have backward : Core.RelSim (Execution.step R) (Execution.step L) Execution.running
      Execution.running (fun r l => r = l) Eq :=
    Core.RelSim.ofShared (fun _ => Iff.rfl) (fun s _ t => (eq s t).symm)
  refine ⟨⟨forward.dom, ?_, forward.seg⟩, ⟨?_, ?_, ?_⟩, ?_, fun _ _ h => congrArg _ h⟩
  · rintro l _ rfl _
    exact refl l
  · rintro r _ rfl
    rfl
  · rintro r _ rfl _
    exact refl _
  · intro r l h active
    obtain ⟨dl, dr, start, sl, sr, matchRun⟩ := backward.seg r l h.symm active
    refine ⟨dl, dr, start, sl, sr, ?_⟩
    intro q run
    obtain ⟨p, matched, states⟩ := matchRun q run
    exact ⟨p, matched, states.symm⟩
  · intro l r h live
    subst r
    obtain ⟨u, step⟩ := Execution.progress L l live
    exact ⟨u, u, u, u, step, .refl _, (eq l u).mp step, .refl _, rfl⟩

#print axioms ProcessCertificate.sound
#print axioms lift_bound_steps
#print axioms BoundaryRule.ofPaths
#print axioms shared_fetch_step
#print axioms syscall_rule
#print axioms Execution.covered_prefix
end NoCompiler.Deployment.Linux
