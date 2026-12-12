import NoCompiler.Deployment.RV64.Linux.ReturningSyscall
import NoCompiler.Deployment.RV64.Sys
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! A stateful boundary for projecting Linux process outcomes into the mixed
RV64 machine. The return-effect order follows LPS `Run.v:apply_effect`
at f1006fe8178338a499b5e5c41be83006c4edd058. The adapter keeps the model
state across steps and represents model decline separately from exit and
fault. The syscall relation supplies the outcomes. -/
namespace NoCompiler.Deployment.Linux
open NoCompiler.Rel
open NoCompiler NoCompiler.Deployment.RV64

abbrev Mem := Word → Byte

structure Effects where
  result : Word
  unmap : List (Region)
  zero : List (Region)
  copies : List (Region × Word)
  writes : List (Word × Byte)

private def inRange (r : Region) (p : Word) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.size

private instance (r : Region) (p : Word) : Decidable (inRange r p) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Effects.touches (e : Effects) (p : Word) : Prop :=
  (∃ r ∈ e.unmap ++ e.zero, inRange r p) ∨
  (∃ c ∈ e.copies, inRange c.1 p) ∨
  (∃ w ∈ e.writes, w.1 = p)

private def clearRange (m : Mem) (r : Region) : Mem :=
  fun p => if inRange r p then 0 else m p

private def copyRange (source m : Mem) (c : Region × Word) : Mem :=
  fun p => if inRange c.1 p then source (c.2 + (p - c.1.base)) else m p

private def writeByte (m : Mem) (w : Word × Byte) : Mem :=
  fun p => if w.1 = p then w.2 else m p

/-- The backing of an unmapped byte is projected as zero. Permission checks
use the updated OS state independently of this backing. Copies read from the
original backing, as in LPS. -/
def Effects.apply (e : Effects) (m : Mem) : Mem :=
  e.writes.foldl writeByte
    (e.copies.foldl (copyRange m) ((e.unmap ++ e.zero).foldl clearRange m))

private theorem fold_frame {α : Type} (step : Mem → α → Mem) (p : Word)
    (xs : List α) (good : ∀ x ∈ xs, ∀ m, step m x p = m p) (m : Mem) :
    (xs.foldl step m) p = m p := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (fun y hy => good y (List.mem_cons_of_mem _ hy)) _).trans
      (good x List.mem_cons_self m)

theorem Effects.frame (e : Effects) (m : Mem) {p : Word} (outside : ¬ e.touches p) :
    e.apply m p = m p := by
  unfold apply
  rw [fold_frame writeByte p _ (fun w hw m => by
    have h : w.1 ≠ p := fun eq => outside (.inr (.inr ⟨w, hw, eq⟩))
    simp [writeByte, h])]
  rw [fold_frame (copyRange m) p _ (fun c hc mem => by
    have h : ¬ inRange c.1 p := fun inside => outside (.inr (.inl ⟨c, hc, inside⟩))
    exact ite_eq_right h)]
  apply fold_frame
  intro r hr mem
  have h : ¬ inRange r p := fun inside => outside (.inl ⟨r, hr, inside⟩)
  exact ite_eq_right h

/-- Identical kernel effects preserve backing agreement outside a zone
when each copy feeding an observed byte reads outside that zone. Clear
and literal write effects need no additional restriction. -/
theorem Effects.apply_congr (e : Effects) {l r : Mem} {Z : Word → Prop}
    (agree : ∀ x, ¬ Z x → l x = r x)
    (copies : ∀ c ∈ e.copies, ∀ x, ¬ Z x →
      (c.1.base.toNat ≤ x.toNat ∧ x.toNat < c.1.base.toNat + c.1.size) →
      ¬ Z (c.2 + (x - c.1.base))) :
    ∀ x, ¬ Z x → e.apply l x = e.apply r x := by
  intro x outside
  have fold {α : Type} (xs : List α) (f g : Mem → α → Mem) (a b : Mem)
      (start : a x = b x)
      (preserve : ∀ y ∈ xs, ∀ p q, p x = q x → f p y x = g q y x) :
      xs.foldl f a x = xs.foldl g b x := by
    induction xs generalizing a b with
    | nil => exact start
    | cons y ys ih =>
      exact ih _ _ (preserve y List.mem_cons_self _ _ start)
        (fun z hz => preserve z (List.mem_cons_of_mem _ hz))
  unfold apply
  refine fold e.writes writeByte writeByte _ _ ?_ ?_
  · refine fold e.copies (copyRange l) (copyRange r) _ _ ?_ ?_
    · exact fold _ _ _ _ _ (agree _ outside) (fun _ _ _ _ h => by simp [clearRange, h])
    · intro c member p q equal
      by_cases hit : inRange c.1 x
      · simpa only [copyRange, if_pos hit] using agree _ (copies c member x outside hit)
      · simpa only [copyRange, if_neg hit] using equal
  · intro w _ _ _ equal
    simp [writeByte, equal]

def returnState (s : State) (e : Effects) (events : List Event) : State :=
  { (s.sysRet e.result).setMem (e.apply s.mem) with trace := s.trace ++ events }

theorem returnState_trace (s : State) (e : Effects) (events : List Event) :
    (returnState s e events).trace = s.trace ++ events := rfl

theorem returnState_effect (s : State) (e : Effects) :
    ReturnEffect e.touches s (returnState s e []) := by
  refine ⟨⟨e.result, ?_⟩, fun _ outside => e.frame s.mem outside⟩
  simp only [returnState, List.append_nil]
  rfl

inductive Outcome (OS : Type) where
  | returned (next : OS) (effects : Effects) (events : List Event)
  | exited (next : OS) (status : Word) (events : List Event)
  | unsupported (number : Word)
  | fault

structure Config (OS : Type) where
  cpu : NoCompiler.ISA.RV64.Mixed.State
  os : OS

inductive Result (OS : Type) where
  | next (config : Config OS)
  | unsupported (number : Word)
  | fault

def applyOutcome {OS : Type} (c : Config OS) : Outcome OS → Result OS
  | .returned os effects events =>
    .next ⟨{ c.cpu with integer := returnState c.cpu.integer effects events }, os⟩
  | .exited os status events =>
    .next ⟨{ c.cpu with integer :=
      { c.cpu.integer.halt status with trace := c.cpu.integer.trace ++ events ++ [.exit status] } }, os⟩
  | .unsupported n => .unsupported n
  | .fault => .fault

/-- Permissions and executable byte checks come from the adapter's model
state. Syscalls receive the pre-call CPU and model state. -/
inductive Step {OS : Type} (img : NoCompiler.ISA.RV64.Mixed.Image) (perm : OS → Perm)
    (canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop)
    (syscall : OS → State → Outcome OS → Prop) : Config OS → Result OS → Prop
  | hardware {c : Config OS} {cpu : NoCompiler.ISA.RV64.Mixed.State} {raw op}
      (fetch : img.fetch c.cpu.integer.pc = some raw)
      (executable : canFetch c.os c.cpu.integer.pc raw.1)
      (decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op)
      (supported : ∀ encoding, op ≠ .unmodeled encoding)
      (step : NoCompiler.ISA.RV64.Mixed.Step img (perm c.os) c.cpu cpu) :
      Step img perm canFetch syscall c (.next ⟨cpu, c.os⟩)
  | syscall {c : Config OS} {out}
      (fetch : img.fetch c.cpu.integer.pc = some (.ordinary, 0x00000073))
      (executable : canFetch c.os c.cpu.integer.pc .ordinary)
      (live : c.cpu.integer.exit = none)
      (allowed : syscall c.os c.cpu.integer out) :
      Step img perm canFetch syscall c (applyOutcome c out)

def Next {OS : Type} (machine : Config OS → Result OS → Prop) (c d : Config OS) : Prop :=
  machine c (.next d)

/-- The existing mixed hardware proofs can consume a permission-checked
process step at any ordinary instruction. The OS state is unchanged. -/
theorem hardware_projection {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → Outcome OS → Prop} {c d : Config OS}
    (ordinary : img.fetch c.cpu.integer.pc ≠ some (.ordinary, 0x00000073))
    (step : Next (Step img perm canFetch syscall) c d) :
    NoCompiler.ISA.RV64.Mixed.Step img Perm.top c.cpu d.cpu ∧ d.os = c.os := by
  unfold Next at step
  generalize resultEq : Result.next d = out at step
  cases step with
  | hardware _ _ _ _ hw =>
    cases resultEq
    exact ⟨hw.mono (Machine.Perm.le_top _), rfl⟩
  | syscall fetch _ _ _ => exact (ordinary fetch).elim

/-- Coverage quantifies over every reachable live configuration and prohibits
both an explicit model decline and vacuous coverage by a missing step. -/
def Covered {OS : Type} (machine : Config OS → Result OS → Prop) (initial : Config OS) : Prop :=
  ∀ c, Core.Steps (Next machine) (fun s => s.cpu.integer.exit = none) initial c →
    c.cpu.integer.exit = none →
      (∃ out, machine c out) ∧ ∀ n, ¬ machine c (.unsupported n)

/-- Model coverage and absence of program faults are separate obligations. -/
def FaultFree {OS : Type} (machine : Config OS → Result OS → Prop) (initial : Config OS) : Prop :=
  ∀ c, Core.Steps (Next machine) (fun s => s.cpu.integer.exit = none) initial c →
    ¬ machine c .fault

#print axioms Effects.frame
#print axioms returnState_effect
#print axioms hardware_projection
end NoCompiler.Deployment.Linux
