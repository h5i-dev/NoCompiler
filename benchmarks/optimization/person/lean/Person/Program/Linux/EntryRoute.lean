import Person.Program.Linux.SharedRoute
open NoCompiler.ISA.RV64

/-! Check the real entry instruction on both images for every coupled
loader handoff. This starts the shared route before any syscall. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.Deployment NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64
open NoCompiler.Deployment.RV64.Elf (initM)

private theorem entry_fetch :
    Person.Program.Original.imgL.fetch 0x8341c#64 = some (.ordinary, 0x022000ef#32) := by
  rw [Person.Program.Original.fetchL]
  decide +kernel

private theorem entry_decode :
    NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x022000ef#32) =
      some (.integer (.jal 1 34)) := by decide +kernel

private theorem entry_shared :
    Person.Program.Original.imgL.fetch 0x8341c#64 = Person.ConvHot.imgR.fetch 0x8341c#64 :=
  shared_fetch _ (by decide +kernel) (by decide +kernel)

theorem initial_entry_route {OS : Type} {policy : Linux.Policy}
    {boot : LinuxRV64.Choice → LinuxRV64.Choice → OS → OS → Prop}
    {model : Model OS} {chooseL chooseR : Selector OS} {osRel : OS → OS → Prop}
    (h : Handoff OS policy boot)
    (bootRelation : boot h.chL h.chR h.osL h.osR → osRel h.osL h.osR)
    (execL : model.executable h.osL 0x8341c .ordinary)
    (execR : model.executable h.osR 0x8341c .ordinary) :
    BoundaryRule (machine model Person.Program.Original.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) (SharedPhase osRel)
      (.current (initialLeft h.inp h.chL h.fp h.osL))
      (.current (initialRight h.inr h.chR h.fp h.osR)) := by
  let l := initialLeft h.inp h.chL h.fp h.osL
  let r := initialRight h.inr h.chR h.fp h.osR
  have agree : SharedPhase osRel (.current l) (.current r) := initial_shared_phase h bootRelation
  have pcL : l.cpu.integer.pc = 0x8341c := rfl
  have pcR := (agm_pc agree.1).symm.trans pcL
  have live : l.cpu.integer.exit = none := rfl
  let target := {l.cpu with integer := (l.cpu.integer.setReg 1 0x83420).setPc 0x8343e}
  let P : Perm := ⟨[], []⟩
  have step : NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL P l.cpu target := by
    apply NoCompiler.ISA.RV64.Mixed.Step.exec (pcL.symm ▸ entry_fetch) entry_decode live trivial
    change (NoCompiler.ISA.RV64.Mixed.execInteger .ordinary (.jal 1 34) l.cpu.integer).map
      (fun s => {l.cpu with integer := s}) = some target
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, pcL, target]
    rfl
  have fetchSame : Person.Program.Original.imgL.fetch l.cpu.integer.pc =
      Person.ConvHot.imgR.fetch l.cpu.integer.pc := pcL.symm ▸ entry_shared
  have fetchedStart : Person.Program.Original.imgL.fetch l.cpu.integer.pc = some (.ordinary, 0x022000ef#32) :=
    (congrArg Person.Program.Original.imgL.fetch pcL).trans entry_fetch
  have noMemPerm (Q : Perm) : P.le Q := by
    constructor
    · intro _ access
      rcases access with ⟨_, member, _⟩
      exact (List.not_mem_nil member).elim
    · intro _ access
      rcases access with ⟨_, member, _⟩
      exact (List.not_mem_nil member).elim
  refine shared_hardware_rule agree live fetchSame ?_ ?_ ?_ ?_ ?_ step ?_
  · intro raw op fetch decoded e member
    rw [fetchedStart] at fetch
    cases fetch
    rw [entry_decode] at decoded
    cases decoded
    have empty : NoCompiler.ISA.RV64.Lowering.Mixed.evs (.ordinary, .integer (.jal 1 34)) l.cpu = [] := rfl
    rw [empty] at member
    exact (List.not_mem_nil member).elim
  · intro raw fetched
    rw [fetchedStart] at fetched
    cases fetched
    exact ⟨pcL.symm ▸ execL, pcR.symm ▸ execR⟩
  · intro raw op fetch decoded encoding
    rw [fetchedStart] at fetch
    cases fetch
    rw [entry_decode] at decoded
    cases decoded
    intro impossible
    cases impossible
  · exact noMemPerm _
  · exact noMemPerm _
  · change (0x8343e : Word) ≠ l.cpu.integer.pc
    rw [pcL]
    decide


theorem fence_no_step {OS : Type} {model : Model OS} {choose : Selector OS}
    {img : NoCompiler.ISA.RV64.Mixed.Image} {c : Config OS}
    (known : img.fetch c.cpu.integer.pc = some (.ordinary, 0x0ff0000f)) :
    ¬ ∃ out, machine model img choose c out := by
  rintro ⟨_, step⟩
  cases step with
  | hardware word _ decoded supported _ =>
    cases Option.some.inj (word.symm.trans known)
    have decode : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x0ff0000f) =
        some (.unmodeled (.ordinary, 0x0ff0000f)) := rfl
    exact supported _ (Option.some.inj (decoded.symm.trans decode))
  | syscall word _ _ _ =>
    exact (by decide : (0x73 : BitVec 32) ≠ 0x0ff0000f)
      (congrArg Prod.snd (Option.some.inj (word.symm.trans known)))

/-- The current LinuxProcess ISA step makes the exact startup FENCE
stuck in both images. This is a matched observation, and a coverage
failure for any admitted execution that reaches this instruction. -/
theorem startup_fence_rule {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {osRel : OS → OS → Prop} {l r : Config OS}
    (rel : SharedPhase osRel (.current l) (.current r))
    (pc : l.cpu.integer.pc = 0xcffdc)
    (live : l.cpu.integer.exit = none) :
    BoundaryRule (machine model Person.Program.Original.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) (SharedPhase osRel) (.current l) (.current r) := by
  have original : Person.Program.Original.imgL.fetch 0xcffdc#64 = some (.ordinary, 0x0ff0000f) := by
    rw [Person.Program.Original.fetchL]
    decide +kernel
  have candidate : Person.ConvHot.imgR.fetch 0xcffdc#64 = some (.ordinary, 0x0ff0000f) :=
    (shared_fetch _ (by decide +kernel) (by decide +kernel)).symm.trans original
  have rpc : r.cpu.integer.pc = 0xcffdc := (agm_pc rel.1).symm.trans pc
  have rlive : r.cpu.integer.exit = none := agm_exit rel.1 ▸ live
  have left : Execution.step (machine model Person.Program.Original.imgL chooseL)
      (.current l) (.stopped l .stuck) :=
    .stuck live (fence_no_step (pc.symm ▸ original))
  have right : Execution.step (machine model Person.ConvHot.imgR chooseR)
      (.current r) (.stopped r .stuck) :=
    .stuck rlive (fence_no_step (rpc.symm ▸ candidate))
  have detL : Core.Det (Execution.step (machine model Person.Program.Original.imgL chooseL)) Execution.running :=
    Execution.step_det (fun _ _ _ => resolved_step_det)
  have detR : Core.Det (Execution.step (machine model Person.ConvHot.imgR chooseR)) Execution.running :=
    Execution.step_det (fun _ _ _ => resolved_step_det)
  exact BoundaryRule.ofChunks detL detR (show (Execution.current l).running from live)
    (show (Execution.current r).running from rlive) left (.refl _) right (.refl _)
    (by intro h; cases h) (by intro h; cases h) ⟨rel.1, rel.2.1, rfl, Iff.rfl⟩

theorem no_coverage_through_fence {OS : Type} {model : Model OS} {choose : Selector OS}
    {initial c : Config OS}
    (reaches : Core.Steps (Next (machine model Person.Program.Original.imgL choose))
      (fun s => s.cpu.integer.exit = none) initial c)
    (pc : c.cpu.integer.pc = 0xcffdc) (live : c.cpu.integer.exit = none) :
    ¬ Covered (machine model Person.Program.Original.imgL choose) initial := by
  intro covered
  apply fence_no_step (model := model) (choose := choose) (c := c) (img := Person.Program.Original.imgL)
  · rw [pc, Person.Program.Original.fetchL]
    decide +kernel
  · exact (covered c reaches live).1

end Person.Program.Linux
