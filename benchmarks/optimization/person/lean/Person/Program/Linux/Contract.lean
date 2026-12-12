import Person.Program.Replacement.OneShot.Elf
import NoCompiler.Deployment.Linux.External
open NoCompiler.ISA.RV64

/-! The exact ELF deployment contract, shared by loader proofs and by
the final relational proof. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64
open NoCompiler.Deployment.RV64.Elf (initM agm_initial)
open Person.Program.Replacement.OneShot.Elf (Zp Zall)

/-- Compare every terminal byte outside the exact file differences. -/
def visible (x : Word) : Prop := ¬ Zp x ∧ ¬ Zall x

noncomputable def initialLeft {OS : Type} (input : Linux.Input) (choice : LinuxRV64.Choice)
    (fp : Reg → Word) (os : OS) : Config OS :=
  ⟨initM Person.ConvHot.elfO input choice fp, os⟩

noncomputable def initialRight {OS : Type} (input : Linux.Input) (choice : LinuxRV64.Choice)
    (fp : Reg → Word) (os : OS) : Config OS :=
  ⟨initM Person.ConvHot.elfR input choice fp, os⟩

/-- Already checked: projected CPU handoffs agree on observable bytes.
The VM relationship is a separate loader obligation. -/
theorem initial_bytes {OS : Type} {inp inr : Linux.Input} {chP chR : LinuxRV64.Choice}
    (coupled : Linux.Coupled inp inr chP chR) (aux : chP.auxiliary = chR.auxiliary)
    (fp : Reg → Word) (osL osR : OS) (a : Word) (seen : visible a) :
    (initialLeft inp chP fp osL).cpu.integer.mem a =
      (initialRight inr chR fp osR).cpu.integer.mem a := by
  have entry : Person.ConvHot.elfP.entry = Person.ConvHot.elfR.entry := rfl
  have phdr := Person.Program.Replacement.OneShot.Elf.phdr_initial inp chP fp
  have patched := agm_initial coupled aux entry Person.Program.Replacement.OneShot.Elf.same_bytes fp
  exact (agm_mem phdr a seen.1).trans (agm_mem patched a seen.2)

/-- Already checked: unchanged code positions fetch the same word.
Reads of a changed header are still subject to the data invariant. -/
theorem shared_fetch (pc : Word) (hc : ¬ Person.ConvHot.Dc.mem pc) (hq : ¬ Person.ConvHot.Dq.mem pc) :
    Person.Program.Original.imgL.fetch pc = Person.ConvHot.imgR.fetch pc :=
  Person.ConvHot.hfetch pc hc hq

structure Model (OS : Type) where
  permissions : OS → Perm
  executable : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop
  admissible : OS → State → Outcome OS → Prop

abbrev Selector (OS : Type) := OS → State → Outcome OS

def machine {OS : Type} (model : Model OS) (img : NoCompiler.ISA.RV64.Mixed.Image) (pick : Selector OS) :=
  NoCompiler.Deployment.Linux.Step img model.permissions model.executable (Resolved model.admissible pick)

/-- Both images are fixed. Each OS choice must have an admitted outcome;
the coupling determines which selectors are compared. -/
def Goal {OS : Type} (model : Model OS) (left right : Config OS)
    (paired : Selector OS → Selector OS → Prop) : Prop :=
  ∀ chooseL chooseR, paired chooseL chooseR →
    Core.ObservableEquiv
      (Execution.step (machine model Person.Program.Original.imgL chooseL))
      (Execution.step (machine model Person.ConvHot.imgR chooseR))
      Execution.running Execution.trace (Execution.observe visible)
      (.current left) (.current right)

/-- Coverage and fault freedom are stronger deployment claims, separate
from equivalence, which compares every terminal outcome class. -/
def CoveredPair {OS : Type} (model : Model OS) (left right : Config OS)
    (chooseL chooseR : Selector OS) : Prop :=
  let L := machine model Person.Program.Original.imgL chooseL
  let R := machine model Person.ConvHot.imgR chooseR
  Covered L left ∧ FaultFree L left ∧ Covered R right ∧ FaultFree R right

/-- The coupling must account for every selector in the claimed deployment
scope, in both directions. A concrete trace cannot witness this property. -/
structure PairComplete {OS : Type} (admissibleL admissibleR : Selector OS → Prop)
    (paired : Selector OS → Selector OS → Prop) : Prop where
  nonempty : ∃ l, admissibleL l
  left : ∀ l, admissibleL l → ∃ r, admissibleR r ∧ paired l r
  right : ∀ r, admissibleR r → ∃ l, admissibleL l ∧ paired l r

/-- Deployment inputs and VM initialization are distinct from the CPU
byte-agreement theorem. Both choices must be legal for their respective
ELFs and carry a proved relation between the initial OS states. -/
structure Handoff (OS : Type) (policy : Linux.Policy)
    (boot : LinuxRV64.Choice → LinuxRV64.Choice → OS → OS → Prop) where
  inp : Linux.Input
  inr : Linux.Input
  chL : LinuxRV64.Choice
  chR : LinuxRV64.Choice
  fp : Reg → Word
  osL : OS
  osR : OS
  legalL : Linux.Legal policy Person.ConvHot.elfO inp chL.toLayout
  legalR : Linux.Legal policy Person.ConvHot.elfR inr chR.toLayout
  coupled : Linux.Coupled inp inr chL chR
  aux : chL.auxiliary = chR.auxiliary
  mapped : boot chL chR osL osR

/-- Fully quantified deployment objective for the exact files. Each admitted
selector on either side gets a paired selector, and all paired selectors
satisfy the observable goal. Coverage and fault freedom, when claimed,
remain separate predicates on those same machines. -/
def PersonGoal {OS : Type} (model : Model OS) {policy : Linux.Policy}
    {boot : LinuxRV64.Choice → LinuxRV64.Choice → OS → OS → Prop}
    (admittedL admittedR : Handoff OS policy boot → Selector OS → Prop)
    (paired : Handoff OS policy boot → Selector OS → Selector OS → Prop) : Prop :=
  ∀ h, PairComplete (admittedL h) (admittedR h) (paired h) ∧
    Goal model (initialLeft h.inp h.chL h.fp h.osL) (initialRight h.inr h.chR h.fp h.osR) (paired h)

/-- Whole-program external equivalence for the exact Person images, with
a resolved process transition supplied by the deployment profile. -/
def PersonExternalGoal {OS : Type}
    (process : NoCompiler.ISA.RV64.Mixed.Image → Selector OS → Config OS → Result OS → Prop)
    {policy : Linux.Policy} {boot : LinuxRV64.Choice → LinuxRV64.Choice → OS → OS → Prop}
    (admittedL admittedR : Handoff OS policy boot → Selector OS → Prop)
    (paired : Handoff OS policy boot → Selector OS → Selector OS → Prop) : Prop :=
  ∀ h, PairComplete (admittedL h) (admittedR h) (paired h) ∧
    ∀ l r, paired h l r →
      Core.ObservableEquiv
        (Execution.step (process Person.Program.Original.imgL l))
        (Execution.step (process Person.ConvHot.imgR r))
        Execution.running Execution.trace Execution.external
        (.current (initialLeft h.inp h.chL h.fp h.osL))
        (.current (initialRight h.inr h.chR h.fp h.osR))

/-- Use the same local boundary rules as the memory-observing proof,
with a deployment invariant that can relate different heap addresses. -/
theorem person_external_of_rules {OS : Type}
    {process : NoCompiler.ISA.RV64.Mixed.Image → Selector OS → Config OS → Result OS → Prop}
    {policy : Linux.Policy} {boot : LinuxRV64.Choice → LinuxRV64.Choice → OS → OS → Prop}
    {admittedL admittedR : Handoff OS policy boot → Selector OS → Prop}
    {paired : Handoff OS policy boot → Selector OS → Selector OS → Prop}
    (Inv : Handoff OS policy boot → Selector OS → Selector OS →
      Execution OS → Execution OS → Prop)
    (complete : ∀ h, PairComplete (admittedL h) (admittedR h) (paired h))
    (det : ∀ img pick c a b, process img pick c a → process img pick c b → a = b)
    (mono : ∀ img pick c t, process img pick c (.next t) →
      Core.TracePrefix c.cpu.integer.trace t.cpu.integer.trace)
    (localRules : ∀ h l r, paired h l r →
      let related := Inv h l r
      related (.current (initialLeft h.inp h.chL h.fp h.osL))
        (.current (initialRight h.inr h.chR h.fp h.osR)) ∧
      (∀ a b, related a b → (a.running ↔ b.running)) ∧
      (∀ a b, related a b → ¬ a.running → Execution.external a b) ∧
      (∀ a b, related a b → a.trace = b.trace) ∧
      (∀ a b, related a b → a.running →
        BoundaryRule (process Person.Program.Original.imgL l) (process Person.ConvHot.imgR r) related a b)) :
    PersonExternalGoal process admittedL admittedR paired := by
  intro h
  refine ⟨complete h, ?_⟩
  intro l r together
  obtain ⟨entry, domain, final, traces, boundaries⟩ := localRules h l r together
  exact externalEquiv_of_rules domain final traces boundaries (det _ _) (det _ _)
    (mono _ _) (mono _ _) entry

/-- One admitted original selector with no equivalent admitted candidate
selector rules out a complete coupling at that handoff. -/
theorem person_goal_refuted_at {OS : Type} {model : Model OS} {policy : Linux.Policy}
    {boot : LinuxRV64.Choice → LinuxRV64.Choice → OS → OS → Prop}
    {admittedL admittedR : Handoff OS policy boot → Selector OS → Prop}
    (h : Handoff OS policy boot) {choose : Selector OS}
    (left : admittedL h choose)
    (unmatched : ∀ pick, admittedR h pick →
      ¬ Goal model (initialLeft h.inp h.chL h.fp h.osL) (initialRight h.inr h.chR h.fp h.osR)
        (fun l r => l = choose ∧ r = pick))
    (paired : Handoff OS policy boot → Selector OS → Selector OS → Prop) :
    ¬ PersonGoal model admittedL admittedR paired := by
  intro goal
  obtain ⟨complete, observed⟩ := goal h
  obtain ⟨pick, legal, together⟩ := complete.left choose left
  apply unmatched pick legal
  intro l r eqs
  rw [eqs.1, eqs.2]
  exact observed choose pick together

end Person.Program.Linux

#print axioms Person.Program.Linux.person_external_of_rules
