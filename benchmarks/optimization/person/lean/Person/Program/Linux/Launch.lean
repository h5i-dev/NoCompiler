import Person.Program.Linux.Contract
open NoCompiler.ISA.RV64.Rel

/-! Relate the exact original and candidate loader states before startup.
The program-header slot and the appended executable page are accounted
for independently of the in-place instruction patches. -/
set_option maxRecDepth 18000

namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64
open NoCompiler.Deployment.RV64.Elf (initM agm_initial)
open Person.Program.Replacement.OneShot.Elf (Zp Zall)
open Person.ConvHot (elfO elfP elfR elf2 newSeg segBytes)

/-- The virtual page added by the exact candidate ELF. -/
def addedPage (a : Word) : Prop := 0x10e000 ≤ a.toNat ∧ a.toNat < 0x10f000

theorem segment_at_initial (a : Word) (outside : ¬ addedPage a) :
    elfO.segmentAt a = elfR.segmentAt a := by
  have miss := Person.Program.Replacement.OneShot.Elf.newSeg_pages a (by unfold addedPage at outside; omega)
  exact (NoCompiler.Deployment.RV64.Elf.addSegment_segmentAt_old elf2 0xf5000 segBytes newSeg a miss).symm

theorem appended_mapping (a : Word) (inside : addedPage a) :
    elfR.segmentAt a = some newSeg := by
  apply NoCompiler.Deployment.RV64.Elf.addSegment_segmentAt_new
  have page : elf2.page = linux4K := rfl
  rw [page]
  change decide (0x10e000 ≤ a.toNat ∧ a.toNat < 0x10f000) = true
  exact decide_eq_true inside

/-- Loader permissions coincide away from the appended page. This
includes the patched instruction words and the rewritten header slot. -/
theorem initial_page_permissions {inp inr : Linux.Input} {chL chR : LinuxRV64.Choice}
    (coupled : Linux.Coupled inp inr chL chR) {a : Word} (outside : ¬ addedPage a) :
    Linux.pageRead elfO chL.toLayout a = Linux.pageRead elfR chR.toLayout a ∧
    Linux.pageWrite elfO chL.toLayout a = Linux.pageWrite elfR chR.toLayout a ∧
    Linux.pageExec elfO chL.toLayout a = Linux.pageExec elfR chR.toLayout a := by
  have segment := segment_at_initial a outside
  have backing : chL.toLayout.mappingAt a = chR.toLayout.mappingAt a := by
    simp only [Linux.Layout.mappingAt, coupled.mappings]
  have stack : Linux.stackContains chL.toLayout a = Linux.stackContains chR.toLayout a := by
    simp only [Linux.stackContains, coupled.stackLo, coupled.stackHi]
  simp only [Linux.pageRead, Linux.pageWrite, Linux.pageExec, Elf.readable, Elf.writable,
    Elf.executable, segment, backing, stack, and_self]

theorem initial_cpu {OS : Type} {policy : Linux.Policy}
    {boot : LinuxRV64.Choice → LinuxRV64.Choice → OS → OS → Prop}
    (h : Handoff OS policy boot) :
    AgM (fun x => Zp x ∨ Zall x)
      (initialLeft h.inp h.chL h.fp h.osL).cpu (initialRight h.inr h.chR h.fp h.osR).cpu := by
  have phdr := Person.Program.Replacement.OneShot.Elf.phdr_initial h.inp h.chL h.fp
  have file := agm_initial h.coupled h.aux (show elfP.entry = elfR.entry from rfl)
    Person.Program.Replacement.OneShot.Elf.same_bytes h.fp
  refine ⟨fun r hr => (phdr.reg r hr).trans (file.reg r hr),
    fun f hf => (phdr.flag f hf).trans (file.flag f hf), ?_,
    phdr.pc.trans file.pc, phdr.aux.trans file.aux⟩
  intro x seen
  exact (phdr.mem x (fun hit => seen (.inl hit))).trans (file.mem x (fun hit => seen (.inr hit)))

/-- The shared phase has the same traces and stop reasons. Local
convolution and caller rules use their existing more precise relations
and return to this one after discharging their live observations. -/
def SharedPhase {OS : Type} (osRel : OS → OS → Prop) (l r : Execution OS) : Prop :=
  AgM (fun x => Zp x ∨ Zall x) l.config.cpu r.config.cpu ∧
  osRel l.config.os r.config.os ∧
  l.stop = r.stop ∧ (l.running ↔ r.running)

theorem initial_shared_phase {OS : Type} {policy : Linux.Policy}
    {boot : LinuxRV64.Choice → LinuxRV64.Choice → OS → OS → Prop}
    {osRel : OS → OS → Prop} (h : Handoff OS policy boot)
    (bootRelation : boot h.chL h.chR h.osL h.osR → osRel h.osL h.osR) :
    SharedPhase osRel (.current (initialLeft h.inp h.chL h.fp h.osL))
      (.current (initialRight h.inr h.chR h.fp h.osR)) := by
  have cpu := initial_cpu h
  refine ⟨cpu, bootRelation h.mapped, ?_, ?_⟩
  · exact congrArg (Option.map Stop.exit) (agm_exit cpu)
  · change _ = none ↔ _ = none
    rw [agm_exit cpu]

theorem SharedPhase.observation {OS : Type} {osRel : OS → OS → Prop}
    {l r : Execution OS} (relation : SharedPhase osRel l r) :
    Execution.observe visible l r := by
  refine ⟨relation.2.2.1, (agm_parts relation.1).2.1, ?_⟩
  intro a visibleByte
  exact agm_mem relation.1 a (fun hit => hit.elim visibleByte.1 visibleByte.2)


/-- Page-rounded maximum end among PT_LOAD segments. Linux v6.12 uses
this base before its optional brk randomization for these ET_EXEC files. -/
def loadEndPage (elf : Elf) : Nat :=
  elf.segments.foldl (fun top seg => max top (seg.pageEnd elf.page)) 0

theorem initial_break_bases :
    loadEndPage elfO = 0x10d000 ∧ loadEndPage elfR = 0x10f000 := by
  decide +kernel

end Person.Program.Linux
