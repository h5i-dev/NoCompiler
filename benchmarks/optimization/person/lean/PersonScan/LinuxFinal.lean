import PersonScan.OneShotElf
import PersonScan.HFastCallerEvidence
import Person.Fast.Heads
import NoCompiler.Rel.Replacement.Mixed.LinuxObservable

/-! Exact Person ELF end-to-end objective for the stateful Linux process.
The conditional derivation below names the local rule families still
required. Unsupported, fault and stuck remain observable outcomes. -/
namespace PersonScan.LinuxFinal
open NoCompiler NoCompiler.Rel NoCompiler.Deployment LinuxProcess ReplaceMixed
open ReplaceMixedElf (initM agm_initial)
open PersonScan.OneShotElf (Zp Zall)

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
  have phdr := PersonScan.OneShotElf.phdr_initial inp chP fp
  have patched := agm_initial coupled aux entry PersonScan.OneShotElf.same_bytes fp
  exact (agm_mem phdr a seen.1).trans (agm_mem patched a seen.2)

/-- Already checked: unchanged code positions fetch the same word.
Reads of a changed header are still subject to the data invariant. -/
theorem shared_fetch (pc : Word) (hc : ¬ Person.ConvHot.Dc.mem pc) (hq : ¬ Person.ConvHot.Dq.mem pc) :
    Person.Orig.imgL.fetch pc = Person.ConvHot.imgR.fetch pc :=
  Person.ConvHot.hfetch pc hc hq

structure Model (OS : Type) where
  permissions : OS → Perm
  executable : OS → Word → RV64Mixed.Width → Prop
  admissible : OS → State → Outcome OS → Prop

abbrev Selector (OS : Type) := OS → State → Outcome OS

def machine {OS : Type} (model : Model OS) (img : RV64Mixed.Image) (pick : Selector OS) :=
  LinuxProcess.Step img model.permissions model.executable (Resolved model.admissible pick)

/-- Both images are fixed. Each OS choice must have an admitted outcome;
the coupling determines which selectors are compared. -/
def Goal {OS : Type} (model : Model OS) (left right : Config OS)
    (paired : Selector OS → Selector OS → Prop) : Prop :=
  ∀ chooseL chooseR, paired chooseL chooseR →
    Core.ObservableEquiv
      (Execution.step (machine model Person.Orig.imgL chooseL))
      (Execution.step (machine model Person.ConvHot.imgR chooseR))
      Execution.running Execution.trace (Execution.observe visible)
      (.current left) (.current right)

/-- Coverage and fault freedom are stronger deployment claims, separate
from equivalence, which compares every terminal outcome class. -/
def CoveredPair {OS : Type} (model : Model OS) (left right : Config OS)
    (chooseL chooseR : Selector OS) : Prop :=
  let L := machine model Person.Orig.imgL chooseL
  let R := machine model Person.ConvHot.imgR chooseR
  Covered L left ∧ FaultFree L left ∧ Covered R right ∧ FaultFree R right

/-- The coupling must account for every selector in the claimed deployment
scope, in both directions. A concrete trace cannot witness this property. -/
structure PairComplete {OS : Type} (admissibleL admissibleR : Selector OS → Prop)
    (paired : Selector OS → Selector OS → Prop) : Prop where
  nonempty : ∃ l, admissibleL l
  left : ∀ l, admissibleL l → ∃ r, admissibleR r ∧ paired l r
  right : ∀ r, admissibleR r → ∃ l, admissibleL l ∧ paired l r

/-- Caller rules require the function-pointer, saved-link and dispatcher
read-frame facts. Conv rules include both heads and packing-to-dot. -/
inductive Route where
  | shared | headers | conv | caller | requant
  deriving DecidableEq

structure Obligations {OS : Type} (model : Model OS) (left right : Config OS)
    (chooseL chooseR : Selector OS) where
  invariant : Execution OS → Execution OS → Prop
  route : Route → Execution OS → Execution OS → Prop
  initial : invariant (.current left) (.current right)
  domain : ∀ l r, invariant l r → (l.running ↔ r.running)
  final : ∀ l r, invariant l r → ¬ l.running → Execution.observe visible l r
  trace : ∀ l r, invariant l r → l.trace = r.trace
  classify : ∀ l r, invariant l r → l.running → ∃ k, route k l r
  check : ∀ k l r, invariant l r → l.running → route k l r →
    BoundaryRule (machine model Person.Orig.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) invariant l r

/-- Conditional end-to-end derivation from generic replacement composition.
The proof of each named local rule for all coupled choices is still owed. -/
theorem person_e2e_of_rules {OS : Type} (model : Model OS)
    {inp inr : Linux.Input} {chP chR : LinuxRV64.Choice} (fp : Reg → Word)
    (osL osR : OS) (paired : Selector OS → Selector OS → Prop)
    (rules : ∀ l r, paired l r →
      Obligations model (initialLeft inp chP fp osL) (initialRight inr chR fp osR) l r) :
    Goal model (initialLeft inp chP fp osL) (initialRight inr chR fp osR) paired := by
  intro pickL pickR coupled
  let proof := rules pickL pickR coupled
  have certificate := ProcessCertificate.ofRules proof.domain proof.final proof.trace
    (fun l r inv live => by
      obtain ⟨k, route⟩ := proof.classify l r inv live
      exact proof.check k l r inv live route)
  exact certificate.sound (fun _ _ _ => resolved_step_det) (fun _ _ _ => resolved_step_det)
    (fun _ _ => step_trace) (fun _ _ => step_trace) proof.initial

/-- The caller's indirect return as a checked stateful boundary. The
caller invariant must establish the link and the mapped executable
fetches. The next boundary may still ignore a1, using the dispatcher map
until its load overwrites a1. -/
theorem caller_return_rule {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {l r : Config OS} {Z : Word → Prop}
    {Inv : Execution OS → Execution OS → Prop}
    (pc : l.cpu.integer.pc = 0x8be48#64)
    (link : l.cpu.integer.reg Reg.ra = 0x89f44#64)
    (live : l.cpu.integer.exit = none)
    (agree : AgV (vAt PersonScan.HFastReturnEvidence.Kdead 0x8be48) Z l.cpu r.cpu)
    (exeL : model.executable l.os l.cpu.integer.pc .ordinary)
    (exeR : model.executable r.os r.cpu.integer.pc .ordinary)
    (post : let l' := {l with cpu := {l.cpu with integer := l.cpu.integer.setPc 0x89f44}}
            let r' := {r with cpu := {r.cpu with integer := r.cpu.integer.setPc 0x89f44}}
            AgV (vAt PersonScan.HFastCallerEvidence.dispatcherMap 0x89f44) Z l'.cpu r'.cpu →
              Inv (.current l') (.current r')) :
    BoundaryRule (machine model Person.Orig.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) Inv (.current l) (.current r) := by
  obtain ⟨hwL, hwR, postAgree⟩ :=
    PersonScan.HFastCallerEvidence.paired_return_to_dispatcher pc link live agree
  let l' := {l with cpu := {l.cpu with integer := l.cpu.integer.setPc 0x89f44}}
  let r' := {r with cpu := {r.cpu with integer := r.cpu.integer.setPc 0x89f44}}
  have rpc : r.cpu.integer.pc = 0x8be48#64 := (agV_pc agree).symm.trans pc
  have rlive : r.cpu.integer.exit = none := (agV_parts agree).2.2.1.symm.trans live
  have fL : Person.Orig.imgL.fetch l.cpu.integer.pc = some (.ordinary, 0x00008067) :=
    (congrArg Person.Orig.imgL.fetch pc).trans PersonScan.HFastReturnEvidence.original_ret_word
  have fR : Person.ConvHot.imgR.fetch r.cpu.integer.pc = some (.ordinary, 0x00008067) := by
    rw [← Person.ConvHot.hfetch r.cpu.integer.pc (by rw [rpc]; decide +kernel)
      (by rw [rpc]; decide +kernel)]
    exact (congrArg Person.Orig.imgL.fetch rpc).trans PersonScan.HFastReturnEvidence.original_ret_word
  have decode : RV64Mixed.decodeFetched (.ordinary, 0x00008067) = some (.integer (.jalr 0 1 0)) := rfl
  have support : ∀ raw, RV64Mixed.Operation.integer (.jalr 0 1 0) ≠ .unmodeled raw := by
    intro raw same
    cases same
  have stepL : Execution.step (machine model Person.Orig.imgL chooseL) (.current l) (.current l') :=
    .take live (lift_hardware hwL fL exeL decode support trivial)
  have stepR : Execution.step (machine model Person.ConvHot.imgR chooseR) (.current r) (.current r') :=
    .take rlive (lift_hardware hwR fR exeR decode support trivial)
  have diffL : Execution.current l ≠ .current l' := by
    intro h
    have atPc := congrArg (fun t : Execution OS => t.config.cpu.integer.pc) h
    change l.cpu.integer.pc = 0x89f44#64 at atPc
    rw [pc] at atPc
    contradiction
  have diffR : Execution.current r ≠ .current r' := by
    intro h
    have atPc := congrArg (fun t : Execution OS => t.config.cpu.integer.pc) h
    change r.cpu.integer.pc = 0x89f44#64 at atPc
    rw [rpc] at atPc
    contradiction
  exact BoundaryRule.ofChunks (Execution.step_det (fun _ _ _ => resolved_step_det))
    (Execution.step_det (fun _ _ _ => resolved_step_det)) live rlive
    stepL (.refl _) stepR (.refl _) diffL diffR (post postAgree)

/-- The resumed dispatcher compares the actual eight-byte load and
overwrites a1 before its old value can be read. Both mappings must permit
the load. The dispatcher invariant can then admit a1 as live again. -/
theorem dispatcher_load_rule {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {l r : Config OS} {Z : Word → Prop}
    {Inv : Execution OS → Execution OS → Prop}
    (pc : l.cpu.integer.pc = 0x89f44#64)
    (live : l.cpu.integer.exit = none)
    (agree : AgV (vAt PersonScan.HFastCallerEvidence.dispatcherMap 0x89f44) Z l.cpu r.cpu)
    (align : aligned (ea l.cpu.integer 8 24) 8)
    (frame : ∀ i < 8, ¬ Z (ea l.cpu.integer 8 24 + BitVec.ofNat 64 i))
    (exeL : model.executable l.os l.cpu.integer.pc .ordinary)
    (exeR : model.executable r.os r.cpu.integer.pc .ordinary)
    (accessL : RV64Mixed.Allowed (model.permissions l.os) (.integer (.load .ld 11 8 24)) l.cpu)
    (accessR : RV64Mixed.Allowed (model.permissions r.os) (.integer (.load .ld 11 8 24)) r.cpu)
    (post : ∀ l' r', RV64Mixed.Step Person.Orig.imgL Perm.top l.cpu l' →
      RV64Mixed.Step Person.ConvHot.imgR Perm.top r.cpu r' →
      l'.integer.pc = 0x89f48#64 → r'.integer.pc = 0x89f48#64 →
      l'.integer.reg Reg.a1 = r'.integer.reg Reg.a1 →
      Inv (.current {l with cpu := l'}) (.current {r with cpu := r'})) :
    BoundaryRule (machine model Person.Orig.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) Inv (.current l) (.current r) := by
  have rpc := (agV_pc agree).symm.trans pc
  have rlive := (agV_parts agree).2.2.1.symm.trans live
  have base : l.cpu.integer.reg 8 = r.cpu.integer.reg 8 :=
    agree.reg (some 8) (by decide +kernel)
  have address : ea l.cpu.integer 8 24 = ea r.cpu.integer 8 24 := by
    unfold ea
    rw [base]
  have word : read64 l.cpu.integer.mem (ea l.cpu.integer 8 24) =
      read64 r.cpu.integer.mem (ea r.cpu.integer 8 24) := by
    rw [← address]
    apply congrArg (BitVec.ofNat 64)
    apply Shared.readLE_congr
    intro i hi
    exact agree.mem _ (frame i hi)
  obtain ⟨l', r', hwL, hwR, nextL, nextR, a1⟩ :=
    PersonScan.HFastCallerEvidence.dispatcher_load_agrees pc rpc live rlive align
      (address ▸ align) word
  have fetched := PersonScan.HFastReturnEvidence.final_dispatcher_overwrites_a1.1
  have fL : Person.Orig.imgL.fetch l.cpu.integer.pc = some (.ordinary, 0x01843583) := by
    have same := shared_fetch (0x89f44#64) (by decide +kernel) (by decide +kernel)
    exact (congrArg Person.Orig.imgL.fetch pc).trans (same.trans fetched)
  have fR : Person.ConvHot.imgR.fetch r.cpu.integer.pc = some (.ordinary, 0x01843583) :=
    (congrArg Person.ConvHot.imgR.fetch rpc).trans fetched
  have decoded : RV64Mixed.decodeFetched (.ordinary, 0x01843583) =
      some (.integer (.load .ld 11 8 24)) := rfl
  have support : ∀ raw, RV64Mixed.Operation.integer (.load .ld 11 8 24) ≠ .unmodeled raw :=
    fun _ h => by cases h
  have changed {c : Config OS} {target : RV64Mixed.State}
      (entry : c.cpu.integer.pc = 0x89f44#64) (next : target.integer.pc = 0x89f48#64) :
      Execution.current c ≠ .current {c with cpu := target} := by
    intro same
    have hp := congrArg (fun t : Execution OS => t.config.cpu.integer.pc) same
    change c.cpu.integer.pc = target.integer.pc at hp
    exact (by decide : (0x89f44#64 : Word) ≠ 0x89f48#64) (entry.symm.trans (hp.trans next))
  exact BoundaryRule.ofChunks (Execution.step_det (fun _ _ _ => resolved_step_det))
    (Execution.step_det (fun _ _ _ => resolved_step_det)) live rlive
    (.take live (lift_hardware hwL fL exeL decoded support accessL)) (.refl _)
    (.take rlive (lift_hardware hwR fR exeR decoded support accessR)) (.refl _)
    (changed pc nextL) (changed rpc nextR) (post l' r' hwL hwR nextL nextR a1)

/-- Run the original ELF to a checked prelude cut under the actual VM.
The alternatives remain explicit until the entry invariant selects a cut. -/
theorem original_prelude {OS : Type} {model : Model OS} {choose : Selector OS}
    {l : Config OS} {finish : State} {n : Nat}
    (pc : l.cpu.integer.pc = 0x8d3e8) (live : l.cpu.integer.exit = none)
    (link : aligned (l.cpu.integer.reg 1) 4)
    (run : Core.Run.N (ReplaceCtxRV64.stepOf Person.ConvFinal.cLc)
      (inDom Person.ConvHot.Drc) n l.cpu.integer finish)
    (access : ReplayAccess Person.ConvFinal.cLc Person.ConvHot.Drc
      model.permissions model.executable l) :
    ∃ u : Config OS,
      (∃ cut ∈ Person.Fast.LPrelude.cuts, u.cpu.integer.pc = cut.1) ∧
      (∀ x, ¬ (NoCompiler.Spec.stackRegion l.cpu.integer 352).mem x →
        u.cpu.integer.mem x = l.cpu.integer.mem x) ∧
      Person.ConvE2E.KeptL l.cpu.integer u.cpu.integer ∧
      Core.Steps (Execution.step (machine model Person.Orig.imgL choose))
        Execution.running (.current l) (.current u) ∧
      ∃ m < n, Core.Run.N (ReplaceCtxRV64.stepOf Person.ConvFinal.cLc)
        (inDom Person.ConvHot.Drc) m u.cpu.integer finish := by
  obtain ⟨bound, u, m, ⟨cut, frame, kept⟩, steps, tail, shorter⟩ :=
    Person.Fast.Heads.left_prefix pc live link run
  exact ⟨{l with cpu := {l.cpu with integer := u}}, cut, frame, kept,
    lift_bound_steps bound steps access, m, shorter, tail⟩

/-- The checked candidate MapSpec handoff lifts into the same Linux model
as the original prelude. Its body-entry layout premise and alternate
endpoints are kept explicit. -/
theorem candidate_body_prelude {OS : Type} {model : Model OS} {choose : Selector OS}
    {r : Config OS} {finish : State} {n : Nat}
    (pc : r.cpu.integer.pc = 0x10e31c) (live : r.cpu.integer.exit = none)
    (link : aligned (r.cpu.integer.reg 1) 4)
    (layout : PersonInitialMap.BodyLayout r.cpu.integer)
    (run : Core.Run.N (ReplaceCtxRV64.stepOf Person.ConvFinal.cRcF)
      (inDom Person.ConvHot.Drc) n r.cpu.integer finish)
    (access : ReplayAccess Person.ConvFinal.cRcF Person.ConvHot.Drc
      model.permissions model.executable r) :
    ∃ v : Config OS, PersonInitialMap.Result v.cpu.integer ∧
      Core.Steps (Execution.step (machine model Person.ConvHot.imgR choose))
        Execution.running (.current r) (.current v) ∧
      ∃ m < n, Core.Run.N (ReplaceCtxRV64.stepOf Person.ConvFinal.cRcF)
        (inDom Person.ConvHot.Drc) m v.cpu.integer finish := by
  obtain ⟨bound, replay⟩ := PersonInitialMap.finalImageBodyToRankZero pc live link layout
  obtain ⟨v, m, post, steps, shorter, tail⟩ := replay run
  exact ⟨{r with cpu := {r.cpu with integer := v}}, post,
    lift_bound_steps bound steps access, m, shorter, tail⟩

/-- Compose the checked body setup and MapSpec in the candidate process.
The replay preserves the aligned link. The invariant at the setup endpoint
supplies the layout. -/
theorem candidate_setup_prelude {OS : Type} {model : Model OS} {choose : Selector OS}
    {r : Config OS} {finish : State} {n : Nat}
    (pc : r.cpu.integer.pc = 0x10e2e0) (live : r.cpu.integer.exit = none)
    (link : aligned (r.cpu.integer.reg 1) 4)
    (run : Core.Run.N (ReplaceCtxRV64.stepOf Person.ConvFinal.cRcF)
      (inDom Person.ConvHot.Drc) n r.cpu.integer finish)
    (access : ReplayAccess Person.ConvFinal.cRcF Person.ConvHot.Drc
      model.permissions model.executable r)
    (layout : ∀ u, u.pc = 0x10e31c →
      Core.Steps (ReplaceCtxRV64.stepOf Person.ConvFinal.cRcF)
        (inDom Person.ConvHot.Drc) r.cpu.integer u →
      PersonInitialMap.BodyLayout u) :
    ∃ v : Config OS, PersonInitialMap.Result v.cpu.integer ∧
      Core.Steps (Execution.step (machine model Person.ConvHot.imgR choose))
        Execution.running (.current r) (.current v) ∧
      ∃ m < n, Core.Run.N (ReplaceCtxRV64.stepOf Person.ConvFinal.cRcF)
        (inDom Person.ConvHot.Drc) m v.cpu.integer finish := by
  obtain ⟨u, m, ⟨uPc, uLive, uLink⟩, setup, tail, shorter⟩ :=
    Person.Fast.Heads.candidate_setup pc live link run
  let body := {r with cpu := {r.cpu with integer := u}}
  have accessBody : ReplayAccess Person.ConvFinal.cRcF Person.ConvHot.Drc
      model.permissions model.executable body :=
    fun s t reached inside step => access s t (setup.trans reached) inside step
  obtain ⟨v, result, bodyPath, k, shorterBody, rest⟩ :=
    candidate_body_prelude (choose := choose) (r := body) uPc uLive (uLink.symm ▸ link)
      (layout u uPc setup) tail accessBody
  have setupPath : Core.Steps (Execution.step (machine model Person.ConvHot.imgR choose))
      Execution.running (.current r) (.current body) :=
    lift_bound_steps Person.ConvFinal.bindR setup access
  exact ⟨v, result, setupPath.trans bodyPath, k, Nat.lt_trans shorterBody shorter, rest⟩

/-- The process-level boundary from the paired convolution entry to the
rank-zero heads. The chunks are stateful Linux paths, so executable mappings
and instruction access checks are part of the evidence. The endpoint
invariant receives the frame agreement on the two distinct loaded images. -/
theorem conv_heads_rule {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {l r u v : Config OS}
    {ZL ZR Z : Word → Prop}
    {Inv : Execution OS → Execution OS → Prop}
    (entryL : l.cpu.integer.pc = 0x8d3e8#64)
    (entryR : r.cpu.integer.pc = 0x8d3e8#64)
    (headL : u.cpu.integer.pc = 0x8d69c#64)
    (headR : v.cpu.integer.pc = 0x10e4a4#64)
    (pathL : Core.Steps (Execution.step (machine model Person.Orig.imgL chooseL))
      Execution.running (.current l) (.current u))
    (pathR : Core.Steps (Execution.step (machine model Person.ConvHot.imgR chooseR))
      Execution.running (.current r) (.current v))
    (agree : ∀ x, ¬ Z x → l.cpu.integer.mem x = r.cpu.integer.mem x)
    (frameL : ∀ x, ¬ ZL x → u.cpu.integer.mem x = l.cpu.integer.mem x)
    (frameR : ∀ x, ¬ ZR x → v.cpu.integer.mem x = r.cpu.integer.mem x)
    (withinL : ∀ x, ZL x → Z x) (withinR : ∀ x, ZR x → Z x)
    (post : (∀ x, ¬ Z x → u.cpu.integer.mem x = v.cpu.integer.mem x) →
      Inv (.current u) (.current v)) :
    BoundaryRule (machine model Person.Orig.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) Inv (.current l) (.current r) := by
  have distinctL : Execution.current l ≠ .current u := by
    intro h
    have equal := congrArg (fun t : Execution OS => t.config.cpu.integer.pc) h
    change l.cpu.integer.pc = u.cpu.integer.pc at equal
    rw [entryL, headL] at equal
    contradiction
  have distinctR : Execution.current r ≠ .current v := by
    intro h
    have equal := congrArg (fun t : Execution OS => t.config.cpu.integer.pc) h
    change r.cpu.integer.pc = v.cpu.integer.pc at equal
    rw [entryR, headR] at equal
    contradiction
  exact BoundaryRule.ofPaths (Execution.step_det (fun _ _ _ => resolved_step_det))
    (Execution.step_det (fun _ _ _ => resolved_step_det)) pathL pathR distinctL distinctR
    (post (Person.Fast.Heads.agree_after_heads agree frameL frameR withinL withinR))

/-- Relate each admissible selector on either side to an admissible
selector on the other. This is the quantifier needed to turn per-pair
results into a claim about sets of OS behaviours. -/
theorem match_all_choices {OS : Type} {model : Model OS} {left right : Config OS}
    {admissibleL admissibleR : Selector OS → Prop}
    {paired : Selector OS → Selector OS → Prop}
    (complete : PairComplete admissibleL admissibleR paired)
    (result : Goal model left right paired) :
    (∀ l, admissibleL l → ∃ r, admissibleR r ∧
      Core.ObservableEquiv (Execution.step (machine model Person.Orig.imgL l))
        (Execution.step (machine model Person.ConvHot.imgR r))
        Execution.running Execution.trace (Execution.observe visible) (.current left) (.current right)) ∧
    (∀ r, admissibleR r → ∃ l, admissibleL l ∧
      Core.ObservableEquiv (Execution.step (machine model Person.Orig.imgL l))
        (Execution.step (machine model Person.ConvHot.imgR r))
        Execution.running Execution.trace (Execution.observe visible) (.current left) (.current right)) := by
  constructor
  · intro l hl
    obtain ⟨r, hr, both⟩ := complete.left l hl
    exact ⟨r, hr, result l r both⟩
  · intro r hr
    obtain ⟨l, hl, both⟩ := complete.right r hr
    exact ⟨l, hl, result l r both⟩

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

theorem person_goal_of_rules {OS : Type} (model : Model OS) {policy : Linux.Policy}
    {boot : LinuxRV64.Choice → LinuxRV64.Choice → OS → OS → Prop}
    {admittedL admittedR : Handoff OS policy boot → Selector OS → Prop}
    {paired : Handoff OS policy boot → Selector OS → Selector OS → Prop}
    (complete : ∀ h, PairComplete (admittedL h) (admittedR h) (paired h))
    (localRules : ∀ h l r, paired h l r → Obligations model
      (initialLeft h.inp h.chL h.fp h.osL) (initialRight h.inr h.chR h.fp h.osR) l r) :
    PersonGoal model admittedL admittedR paired := by
  intro h
  exact ⟨complete h, person_e2e_of_rules model h.fp h.osL h.osR (paired h) (localRules h)⟩

#print axioms initial_bytes
#print axioms person_e2e_of_rules
#print axioms match_all_choices
#print axioms caller_return_rule
#print axioms dispatcher_load_rule
#print axioms original_prelude
#print axioms candidate_setup_prelude
#print axioms conv_heads_rule
#print axioms person_goal_of_rules
end PersonScan.LinuxFinal
