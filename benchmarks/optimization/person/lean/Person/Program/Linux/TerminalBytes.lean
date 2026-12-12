import Person.Program.Linux.LoadedModel
import Person.Program.Runtime.TLS.Store
open NoCompiler.ISA.RV64

/-! Terminal raw bytes are part of the existing Person observation.
A memory difference at a running state is insufficient by itself:
the following results use finished runs or the checked exit projection. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

theorem terminal_byte_refutes_pair {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {l r : Config OS} {u v : Execution OS} {a : Word}
    (left : Core.Run (Execution.step (machine model Person.Program.Original.imgL chooseL))
      Execution.running (.current l) u)
    (right : Core.Run (Execution.step (machine model Person.ConvHot.imgR chooseR))
      Execution.running (.current r) v)
    (seen : visible a) (different : u.config.cpu.integer.mem a ≠ v.config.cpu.integer.mem a) :
    ¬ Core.ObservableEquiv (Execution.step (machine model Person.Program.Original.imgL chooseL))
      (Execution.step (machine model Person.ConvHot.imgR chooseR)) Execution.running Execution.trace
      (Execution.observe visible) (.current l) (.current r) := by
  intro equiv
  obtain ⟨v', run, obs⟩ := equiv.leftResult u left
  have det : Core.Det (Execution.step (machine model Person.ConvHot.imgR chooseR)) Execution.running :=
    Execution.step_det (fun _ _ _ => resolved_step_det)
  have same := Core.Run.det det run right
  subst v'
  exact different (obs.2.2 a seen)

theorem terminal_stop_refutes_pair {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {l r : Config OS} {u v : Execution OS}
    (left : Core.Run (Execution.step (machine model Person.Program.Original.imgL chooseL))
      Execution.running (.current l) u)
    (right : Core.Run (Execution.step (machine model Person.ConvHot.imgR chooseR))
      Execution.running (.current r) v)
    (different : u.stop ≠ v.stop) :
    ¬ Core.ObservableEquiv (Execution.step (machine model Person.Program.Original.imgL chooseL))
      (Execution.step (machine model Person.ConvHot.imgR chooseR)) Execution.running Execution.trace
      (Execution.observe visible) (.current l) (.current r) := by
  intro equiv
  obtain ⟨v', run, obs⟩ := equiv.leftResult u left
  have det : Core.Det (Execution.step (machine model Person.ConvHot.imgR chooseR)) Execution.running :=
    Execution.step_det (fun _ _ _ => resolved_step_det)
  exact different (obs.1.trans (congrArg Execution.stop (Core.Run.det det run right)))

/-- The published TLS link is entirely in the existing visible region. -/
theorem tls_link_visible (i : Nat) (hi : i < 8) :
    visible (0x10c650#64 + BitVec.ofNat 64 i) := by
  unfold visible
  change ¬ Person.Program.Replacement.OneShot.Elf.Zp _ ∧ ¬ Person.Program.Replacement.OneShot.Elf.Zall _
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- For terminal executions of the exact images, the published link
can be compared as a word using the existing bytewise observation. -/
theorem terminal_tls_word_refutes_pair {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {l r : Config OS} {u v : Execution OS}
    (left : Core.Run (Execution.step (machine model Person.Program.Original.imgL chooseL))
      Execution.running (.current l) u)
    (right : Core.Run (Execution.step (machine model Person.ConvHot.imgR chooseR))
      Execution.running (.current r) v)
    (different : read64 u.config.cpu.integer.mem 0x10c650 ≠
      read64 v.config.cpu.integer.mem 0x10c650) :
    ¬ Core.ObservableEquiv (Execution.step (machine model Person.Program.Original.imgL chooseL))
      (Execution.step (machine model Person.ConvHot.imgR chooseR)) Execution.running Execution.trace
      (Execution.observe visible) (.current l) (.current r) := by
  intro equiv
  obtain ⟨v', run, obs⟩ := equiv.leftResult u left
  have det : Core.Det (Execution.step (machine model Person.ConvHot.imgR chooseR)) Execution.running :=
    Execution.step_det (fun _ _ _ => resolved_step_det)
  have same := Core.Run.det det run right
  subst v'
  apply different
  exact congrArg (BitVec.ofNat 64) (Machine.readLE_congr fun i hi =>
    obs.2.2 _ (tls_link_visible i hi))

def exitReply (c : Config NoCompiler.Deployment.Linux.LPSStartup.OS) : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS :=
  let status := c.cpu.integer.reg Reg.a0 &&& 255#64
  .exited {c.os with halted := some status} status []

theorem terminal_exit_with_memory {img : NoCompiler.ISA.RV64.Mixed.Image} {choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {initial c : Config NoCompiler.Deployment.Linux.LPSStartup.OS}
    (prefixRun : Core.Steps (Execution.step (machine startupModel img choose))
      Execution.running (.current initial) (.current c))
    (live : c.cpu.integer.exit = none)
    (fetch : img.fetch c.cpu.integer.pc = some (.ordinary, 0x73))
    (mapped : startupModel.executable c.os c.cpu.integer.pc .ordinary)
    (number : c.cpu.integer.reg Reg.a7 = 93#64 ∨ c.cpu.integer.reg Reg.a7 = 94#64)
    (selected : exitReply c = choose c.os c.cpu.integer) :
    ∃ terminal, Core.Run (Execution.step (machine startupModel img choose))
      Execution.running (.current initial) terminal ∧
      terminal.stop = some (.exit (c.cpu.integer.reg Reg.a0 &&& 255#64)) ∧
      terminal.config.cpu.integer.mem = c.cpu.integer.mem := by
  have allowed : Resolved startupModel.admissible choose c.os c.cpu.integer (exitReply c) :=
    ⟨selected, NoCompiler.Deployment.Linux.LPSStartup.Request.exit number⟩
  have edge : Execution.step (machine startupModel img choose) (.current c)
      (Execution.follow c (applyOutcome c (exitReply c))) :=
    .take live (.syscall fetch mapped live allowed)
  let terminal := Execution.follow c (applyOutcome c (exitReply c))
  have finished : ¬ terminal.running := by
    change ¬ some (c.cpu.integer.reg Reg.a0 &&& 255#64) = none
    intro same
    cases same
  have appendRun {X : Type} {step : X → X → Prop} {D : X → Prop} {s t u : X}
      (p : Core.Steps step D s t) (tail : Core.Run step D t u) : Core.Run step D s u := by
    induction p with
    | refl => exact tail
    | step inside first _ ih => exact .step inside first (ih tail)
  exact ⟨terminal, appendRun prefixRun (.step live edge (.done finished)), rfl, rfl⟩


/-- Any checked arrival at the unmodeled FENCE ends with the same backing
and the explicit stuck reason in this version of LinuxProcess. -/
theorem terminal_fence {OS : Type} {model : Model OS} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {choose : Selector OS} {initial c : Config OS}
    (path : Core.Steps (Execution.step (machine model img choose)) Execution.running
      (.current initial) (.current c))
    (live : c.cpu.integer.exit = none)
    (fence : img.fetch c.cpu.integer.pc = some (.ordinary, 0x0ff0000f)) :
    Core.Run (Execution.step (machine model img choose)) Execution.running
      (.current initial) (.stopped c .stuck) := by
  have tail : Core.Run (Execution.step (machine model img choose)) Execution.running
      (.current c) (.stopped c .stuck) :=
    .step live (.stuck live (fence_no_step fence)) (.done (fun h => h))
  have appendRun {X : Type} {step : X → X → Prop} {D : X → Prop} {s t u : X}
      (steps : Core.Steps step D s t) (rest : Core.Run step D t u) : Core.Run step D s u := by
    induction steps with
    | refl => exact rest
    | step inside first _ ih => exact .step inside first (ih rest)
  exact appendRun path tail

/-- A prefix ending at a live, unmodeled FENCE fails process coverage.
This result uses the absence of a transition, independently of the
predicate that excludes modeled program faults. -/
theorem reached_fence_excludes_coverage {OS : Type} {model : Model OS}
    {img : NoCompiler.ISA.RV64.Mixed.Image} {choose : Selector OS} {initial c : Config OS}
    (path : Core.Steps (Execution.step (machine model img choose)) Execution.running
      (.current initial) (.current c))
    (live : c.cpu.integer.exit = none)
    (fence : img.fetch c.cpu.integer.pc = some (.ordinary, 0x0ff0000f)) :
    ¬ Covered (machine model img choose) initial := by
  have currentPrefix {start finish : Execution OS}
      (steps : Core.Steps (Execution.step (machine model img choose)) Execution.running start finish) :
      ∀ x y, start = .current x → finish = .current y →
        Core.Steps (Next (machine model img choose))
          (fun z => z.cpu.integer.exit = none) x y := by
    induction steps with
    | refl =>
      intro x y startEq finishEq
      cases Execution.current.inj (startEq.symm.trans finishEq)
      exact .refl _
    | step _ first rest ih =>
      intro x y startEq finishEq
      subst startEq
      cases first with
      | stuck _ _ =>
        cases rest with
        | refl => cases finishEq
        | step running _ _ => exact False.elim running
      | @take c out now edge =>
        cases out with
        | next next => exact .step now edge (ih next y rfl finishEq)
        | unsupported _ =>
          cases rest with
          | refl => cases finishEq
          | step running _ _ => exact False.elim running
        | fault =>
          cases rest with
          | refl => cases finishEq
          | step running _ _ => exact False.elim running
  intro coverage
  exact fence_no_step fence (coverage c (currentPrefix path initial c rfl rfl) live).1

/-- The linked instruction immediately following the TLS publication
changes only a register and the PC. -/
theorem tls_move_to_fence {OS : Type} {model : Model OS} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {choose : Selector OS} {s t : Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0xcffda)
    (edge : Next (machine model img choose) s t) :
    t.cpu.integer.pc = 0xcffdc ∧ t.cpu.integer.mem = s.cpu.integer.mem ∧
      t.cpu.integer.exit = s.cpu.integer.exit := by
  have orig : Person.Program.Original.imgL.fetch 0xcffda#64 = some (.compressed, 0x8412) := by
    rw [Person.Program.Original.fetchL]
    decide +kernel
  have fetch : img.fetch s.cpu.integer.pc = some (.compressed, 0x8412) := by
    rw [pc]
    rcases image with rfl | rfl
    · exact orig
    · exact (shared_fetch _ (by decide +kernel) (by decide +kernel)).symm.trans orig
  obtain ⟨hw, _⟩ := hardware_projection (by rw [fetch]; decide) edge
  have decode : NoCompiler.ISA.RV64.Mixed.decodeFetched (.compressed, 0x8412#32) =
      some (.integer (.rop .add 8 0 4)) := by decide +kernel
  have actual := NoCompiler.ISA.RV64.Rel.MixedBlock.execInteger_of_bound fetch decode hw
  have result : NoCompiler.ISA.RV64.Mixed.execInteger .compressed (.rop .add 8 0 4) s.cpu.integer =
      some ((s.cpu.integer.setReg 8 (s.cpu.integer.reg 4)).setPc 0xcffdc) := by
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, pc, NoCompiler.ISA.RV64.State.reg_zero,
      evalR, Option.map_some]
    rw [show (0 : Word) + s.cpu.integer.reg 4 = s.cpu.integer.reg 4 from BitVec.zero_add _]
    rfl
  have eq := Option.some.inj (actual.symm.trans result)
  rw [eq]
  exact ⟨rfl, NoCompiler.ISA.RV64.State.setReg_mem _ _ _, NoCompiler.ISA.RV64.State.setReg_exit _ _ _⟩


/-- In the current machine, if both reached TLS publications store unequal
links into the same visible word, the immediately following FENCE preserves
the mismatch in the actual terminal observable. The two prefix runs are
the reachability obligations for this diagnostic. -/
theorem reached_tls_links_refute_pair {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS}
    {initialL initialR l r u v atFenceL atFenceR : Config OS}
    (pathL : Core.Steps (Execution.step (machine model Person.Program.Original.imgL chooseL))
      Execution.running (.current initialL) (.current l))
    (pathR : Core.Steps (Execution.step (machine model Person.ConvHot.imgR chooseR))
      Execution.running (.current initialR) (.current r))
    (pcL : l.cpu.integer.pc = 0xcffd8) (pcR : r.cpu.integer.pc = 0xcffd8)
    (liveL : l.cpu.integer.exit = none) (liveR : r.cpu.integer.exit = none)
    (nextLiveL : u.cpu.integer.exit = none) (nextLiveR : v.cpu.integer.exit = none)
    (base : l.cpu.integer.reg 13 = r.cpu.integer.reg 13)
    (alignedStore : aligned (l.cpu.integer.reg 13 + 8) 8)
    (different : l.cpu.integer.reg 14 ≠ r.cpu.integer.reg 14)
    (whereVisible : ∀ i < 8, visible (l.cpu.integer.reg 13 + 8 + BitVec.ofNat 64 i))
    (storeL : Next (machine model Person.Program.Original.imgL chooseL) l u)
    (storeR : Next (machine model Person.ConvHot.imgR chooseR) r v)
    (movePcL : u.cpu.integer.pc = 0xcffda) (movePcR : v.cpu.integer.pc = 0xcffda)
    (moveL : Next (machine model Person.Program.Original.imgL chooseL) u atFenceL)
    (moveR : Next (machine model Person.ConvHot.imgR chooseR) v atFenceR) :
    ¬ Core.ObservableEquiv (Execution.step (machine model Person.Program.Original.imgL chooseL))
      (Execution.step (machine model Person.ConvHot.imgR chooseR)) Execution.running Execution.trace
      (Execution.observe visible) (.current initialL) (.current initialR) := by
  obtain ⟨a, visibleByte, byte⟩ :=
    tls_visible_link_difference pcL pcR base alignedStore different whereVisible storeL storeR
  obtain ⟨fencePcL, memL, fenceLiveL⟩ := tls_move_to_fence (.inl rfl) movePcL moveL
  obtain ⟨fencePcR, memR, fenceLiveR⟩ := tls_move_to_fence (.inr rfl) movePcR moveR
  have word : Person.Program.Original.imgL.fetch 0xcffdc#64 = some (.ordinary, 0x0ff0000f) := by
    rw [Person.Program.Original.fetchL]
    decide +kernel
  have wordR : Person.ConvHot.imgR.fetch 0xcffdc#64 = some (.ordinary, 0x0ff0000f) :=
    (shared_fetch _ (by decide +kernel) (by decide +kernel)).symm.trans word
  have terminalL := terminal_fence
    (pathL.trans (.step liveL (.take liveL storeL) (.step nextLiveL (.take nextLiveL moveL) (.refl _))))
    (fenceLiveL.trans nextLiveL) (fencePcL.symm ▸ word)
  have terminalR := terminal_fence
    (pathR.trans (.step liveR (.take liveR storeR) (.step nextLiveR (.take nextLiveR moveR) (.refl _))))
    (fenceLiveR.trans nextLiveR) (fencePcR.symm ▸ wordR)
  apply terminal_byte_refutes_pair terminalL terminalR visibleByte
  change atFenceL.cpu.integer.mem a ≠ atFenceR.cpu.integer.mem a
  simpa only [memL, memR] using byte

end Person.Program.Linux
