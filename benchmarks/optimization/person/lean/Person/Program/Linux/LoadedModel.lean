import Person.Program.Linux.EntryRoute
import Person.Program.Linux.BreakLayout
open NoCompiler.ISA.RV64

/-! Instantiate the existing LPS-backed startup fragment from the
actual ELF load spans and handoff maps for the nonrandomized ET_EXEC
profile. Model coverage remains separate. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment NoCompiler.Deployment.Linux

private def loadRegion (elf : Elf) (seg : Segment) : Region :=
  ⟨BitVec.ofNat 64 (seg.pageStart elf.page), seg.pageEnd elf.page - seg.pageStart elf.page⟩

private def mapRegion (m : Linux.Mapping) : Region := ⟨BitVec.ofNat 64 m.base, m.size⟩

def loadedOS (elf : Elf) (layout : Linux.Layout) (limit : Nat) : NoCompiler.Deployment.Linux.LPSStartup.OS :=
  let stack : Region := ⟨BitVec.ofNat 64 layout.stackLo, layout.stackHi - layout.stackLo⟩
  let finish := BitVec.ofNat 64 (loadEndPage elf)
  let rd := (elf.segments.filter fun s => s.readable && !s.writable).map (loadRegion elf) ++
    (layout.mappings.filter fun m => m.readable && !m.writable).map mapRegion
  let wr := stack :: ((elf.segments.filter Segment.writable).map (loadRegion elf) ++
    (layout.mappings.filter Linux.Mapping.writable).map mapRegion)
  let exec := (elf.segments.filter Segment.executable).map (loadRegion elf) ++
    (layout.mappings.filter Linux.Mapping.executable).map mapRegion
  ⟨{ startBrk := finish
     currentBrk := finish
     initialSp := layout.sp
     vmLimit := limit
     reserved := stack :: (elf.segments.map (loadRegion elf) ++ layout.mappings.map mapRegion)
     liveGrants := []
     initialPerm := ⟨rd, wr⟩
     execRegions := exec
     heapPages := [] }, none, none⟩

def loadedBoot (limit : Nat) (l r : LinuxRV64.Choice) (osL osR : NoCompiler.Deployment.Linux.LPSStartup.OS) : Prop :=
  osL = loadedOS Person.ConvHot.elfO l.toLayout limit ∧
  osR = loadedOS Person.ConvHot.elfR r.toLayout limit

def startupModel : Model NoCompiler.Deployment.Linux.LPSStartup.OS :=
  ⟨fun os => os.vm.perm, fun os => os.vm.canFetch, NoCompiler.Deployment.Linux.LPSStartup.Request⟩

private theorem code_load_exec {elf : Elf} {layout : Linux.Layout} {limit : Nat}
    {seg : Segment} (present : seg ∈ elf.segments) (exe : seg.executable = true)
    {pc : Word} {w : NoCompiler.ISA.RV64.Mixed.Width} (covers : (loadRegion elf seg).covers pc w.bytes.toNat) :
    (loadedOS elf layout limit).vm.canFetch pc w := by
  refine ⟨loadRegion elf seg, ?_, covers⟩
  apply List.mem_append_left
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨present, exe⟩)


/-- An instruction within the actual executable LOAD selected by the ELF
loader has a fetch grant in the boot VM. This uses the whole width of
the mixed instruction. -/
theorem loaded_code_fetch {elf : Elf} {layout : Linux.Layout} {limit : Nat}
    {seg : Segment} {pc : Word} {w : NoCompiler.ISA.RV64.Mixed.Width}
    (mapped : elf.segmentAt pc = some seg) (exec : seg.executable = true)
    (complete : pc.toNat + w.bytes.toNat ≤ seg.pageEnd elf.page) :
    (loadedOS elf layout limit).vm.canFetch pc w := by
  have selected := List.find?_some mapped
  simp only [Segment.pagesContain, decide_eq_true_eq] at selected
  have member : seg ∈ elf.segments := List.mem_reverse.mp (List.mem_of_find?_eq_some mapped)
  have small : seg.pageStart elf.page < 2 ^ 64 := Nat.lt_of_le_of_lt selected.1 pc.isLt
  have baseNat : (BitVec.ofNat 64 (seg.pageStart elf.page)).toNat = seg.pageStart elf.page := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have baseLe : BitVec.ofNat 64 (seg.pageStart elf.page) ≤ pc :=
    BitVec.le_def.mpr (baseNat.symm ▸ selected.1)
  apply code_load_exec member exec
  change (pc - BitVec.ofNat 64 (seg.pageStart elf.page)).toNat + w.bytes.toNat ≤
    seg.pageEnd elf.page - seg.pageStart elf.page
  rw [BitVec.toNat_sub_of_le baseLe, baseNat]
  omega

theorem loaded_entry_exec (layout : Linux.Layout) (limit : Nat) :
    (loadedOS Person.ConvHot.elfO layout limit).vm.canFetch 0x8341c .ordinary ∧
    (loadedOS Person.ConvHot.elfR layout limit).vm.canFetch 0x8341c .ordinary := by
  have text : Person.Program.Original.textSeg ∈ Person.ConvHot.elfO.segments :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have textR : Person.Program.Original.textSeg ∈ Person.ConvHot.elfR.segments :=
    List.mem_append_left _ text
  exact ⟨code_load_exec text (by decide) (by unfold Machine.Region.covers; decide +kernel),
    code_load_exec textR (by decide) (by unfold Machine.Region.covers; decide +kernel)⟩

theorem loaded_initial_route {policy : Linux.Policy} {limit : Nat}
    {chooseL chooseR : Selector NoCompiler.Deployment.Linux.LPSStartup.OS} {osRel : NoCompiler.Deployment.Linux.LPSStartup.OS → NoCompiler.Deployment.Linux.LPSStartup.OS → Prop}
    (h : Handoff NoCompiler.Deployment.Linux.LPSStartup.OS policy (loadedBoot limit))
    (related : osRel (loadedOS Person.ConvHot.elfO h.chL.toLayout limit)
      (loadedOS Person.ConvHot.elfR h.chR.toLayout limit)) :
    BoundaryRule (machine startupModel Person.Program.Original.imgL chooseL)
      (machine startupModel Person.ConvHot.imgR chooseR) (SharedPhase osRel)
      (.current (initialLeft h.inp h.chL h.fp h.osL))
      (.current (initialRight h.inr h.chR h.fp h.osR)) := by
  have ⟨loadedL, loadedR⟩ := h.mapped
  apply initial_entry_route h
  · intro _
    rwa [loadedL, loadedR]
  · exact loadedL.symm ▸ (loaded_entry_exec h.chL.toLayout limit).1
  · exact loadedR.symm ▸ (loaded_entry_exec h.chR.toLayout limit).2


/-- The request relation provides an explicit answer or decline for
every input to the adapter. This is totality of the resolver relation,
independent of whether the live process reaches unsupported requests. -/
theorem startup_response_exists (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (s : State) :
    ∃ out, startupModel.admissible os s out := by
  change ∃ out, NoCompiler.Deployment.Linux.LPSStartup.Request os s out
  by_cases brk : s.reg Reg.a7 = 214#64
  · by_cases query : s.reg Reg.a0 = 0 ∨ s.reg Reg.a0 < os.vm.startBrk
    · exact ⟨_, .brk (.query brk query)⟩
    have nonzero : s.reg Reg.a0 ≠ 0 := fun zero => query (.inl zero)
    have minimum : os.vm.startBrk ≤ s.reg Reg.a0 := by
      have h : ¬ s.reg Reg.a0 < os.vm.startBrk := fun bad => query (.inr bad)
      exact BitVec.le_def.mpr (Nat.le_of_not_gt (fun lt => h (BitVec.lt_def.mpr lt)))
    by_cases valid : os.vm.currentBrk ≠ 0 ∧ os.vm.currentBrk ≤ s.reg Reg.a0
    · exact ⟨_, .brk (.unchanged brk nonzero minimum valid.1 valid.2)⟩
    have declines : os.vm.currentBrk = 0 ∨ s.reg Reg.a0 < os.vm.currentBrk := by
      by_cases old : os.vm.currentBrk = 0
      · exact .inl old
      · right
        apply BitVec.lt_def.mpr
        apply Nat.lt_of_not_ge
        exact fun order => valid ⟨old, BitVec.le_def.mpr order⟩
    have declined : NoCompiler.Deployment.Linux.Brk.Call os.vm s (.unsupported (s.reg Reg.a7)) :=
      .unsupported (.inr ⟨nonzero, minimum, declines⟩)
    rw [brk] at declined
    exact ⟨_, .brkUnsupported brk declined⟩
  by_cases tid : s.reg Reg.a7 = 96#64
  · obtain ⟨os', effect, request, _, _⟩ := NoCompiler.Deployment.Linux.LPSStartup.set_tid_address_supported (os := os) tid
    exact ⟨.returned os' effect [], request⟩
  by_cases exited : s.reg Reg.a7 = 93#64 ∨ s.reg Reg.a7 = 94#64
  · exact ⟨_, .exit exited⟩
  exact ⟨_, .unsupported ⟨brk, tid, fun h => exited (.inl h), fun h => exited (.inr h)⟩⟩

theorem exists_admissible_selector :
    ∃ choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS, ∀ os s, startupModel.admissible os s (choose os s) := by
  classical
  exact ⟨fun os s => Classical.choose (startup_response_exists os s),
    fun os s => Classical.choose_spec (startup_response_exists os s)⟩

end Person.Program.Linux
