import PersonScan.ConvEvalPrefix

namespace PersonScan.DispatchProcess

open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixed
open PersonScan.CallerPlans PersonScan.CallerProvenance PersonScan.ConvEvalFrame

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

private theorem bound_image {img : RV64Mixed.Image} {code : Code}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (proof : bound code) : bindB img code = true :=
  image.elim (fun h => h.symm ▸ proof.1) (fun h => h.symm ▸ proof.2)

private theorem take {σ : Type} {step : σ → σ → Prop} {D : σ → Prop} {s t : σ}
    (run : Core.Run step D s t) (active : D s) :
    ∃ u, step s u ∧ Core.Run step D u t := by
  cases run with
  | done stopped => exact (stopped active).elim
  | step _ one tail => exact ⟨_, one, tail⟩

private theorem split_run {σ : Type} {step : σ → σ → Prop} {D E : σ → Prop} {s t : σ}
    (sub : ∀ u, D u → E u) (run : Core.Run step E s t) :
    ∃ mid, Core.Run step D s mid ∧ Core.Run step E mid t := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨mid, _, head, suffix, _, _⟩ := n.split sub
  exact ⟨mid, head, Core.Run.ofN suffix⟩

def RegistrationPC (s : State) : Prop :=
  inDom RegisterConv.domain s ∨ s.pc = 0x8b8e4 ∨ inDom StoreCallback.domain s ∨ s.pc = 0x90978

/-- The real registration setup and linked RegisterOp install ConvEval in
the concrete object before returning to the setup's continuation. -/
theorem register_conv_process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b8d0) (live : s.cpu.integer.exit = none)
    (alignedLink : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => RegistrationPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x8b8e8 ∧ Registered t.cpu.integer.mem (s.cpu.integer.reg 10) := by
  obtain ⟨a, setup, rest⟩ := split_run
    (D := fun c : LinuxProcess.Config OS => inDom RegisterConv.domain c.cpu.integer)
    (fun _ h => Or.inl h) run
  have base := contiguous_aligned_process_run (n := 5)
    (bound_image image registerConv_bound) (by decide) (by decide +kernel) setup (by rw [entry]; decide)
  obtain ⟨atCall, aLive, ra, obj, callback⟩ := prefixAtExit base (register_conv entry live alignedLink)
    (fun u proved active =>
      (by decide : ¬ RegisterConv.domain.mem 0x8b8e4) (proved.1 ▸ active.1))
  obtain ⟨b, enters, rest⟩ := take rest (Or.inr (Or.inl atCall))
  have bEq := ordinary_process_effect image atCall (raw := 0x07c080e7)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x07c080e7) =
      some (.integer (.jalr 1 1 124)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x8b8e8).setPc 0x9095c)
    (by simp only [RV64Mixed.execInteger, atCall, ra]; rfl) enters
  have bPc : b.cpu.integer.pc = 0x9095c := congrArg State.pc bEq
  have bLive : b.cpu.integer.exit = none := by
    rw [bEq, State.setPc_exit, State.setReg_exit, aLive]
  have bLink : b.cpu.integer.reg 1 = 0x8b8e8 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  have bObj : b.cpu.integer.reg 10 = s.cpu.integer.reg 10 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide), obj]
  have bFn : b.cpu.integer.reg 13 = 0x8b8f4 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 13 (by decide), callback]
  obtain ⟨c, writes, rest⟩ := split_run
    (D := fun c : LinuxProcess.Config OS => inDom StoreCallback.domain c.cpu.integer)
    (fun _ h => Or.inr (Or.inr (Or.inl h))) rest
  have writeRun := contiguous_aligned_process_run (n := 7)
    (bound_image image storeCallback_bound) (by decide) (by decide +kernel) writes (by rw [bPc]; decide)
  obtain ⟨cPc, _, cRa, registered⟩ := prefixAtExit writeRun
    (store_callback bPc bLive (by rw [bLink]; decide) bFn)
    (fun u proved active =>
      (by decide : ¬ StoreCallback.domain.mem 0x90978) (proved.1 ▸ active.1))
  obtain ⟨r, returns, rest⟩ := take rest (Or.inr (Or.inr (Or.inr cPc)))
  have rEq := ordinary_process_effect image cPc (raw := 0x00008067)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x00008067) =
      some (.integer (.jalr 0 1 0)) by decide) (by decide)
    (endState := c.cpu.integer.setPc 0x8b8e8)
    (by simp only [RV64Mixed.execInteger, cRa, bLink, RV64.Lower.setReg_zero]; rfl) returns
  have rPc : r.cpu.integer.pc = 0x8b8e8 := congrArg State.pc rEq
  have outside : ¬ RegistrationPC r.cpu.integer := by
    intro active
    rcases active with h | h | h | h
    · exact (by decide : ¬ RegisterConv.domain.mem 0x8b8e8) (rPc ▸ h.1)
    · exact (by decide : (0x8b8e8 : Word) ≠ 0x8b8e4) (rPc.symm.trans h)
    · exact (by decide : ¬ StoreCallback.domain.mem 0x8b8e8) (rPc ▸ h.1)
    · exact (by decide : (0x8b8e8 : Word) ≠ 0x90978) (rPc.symm.trans h)
  have final := (Core.Run.toN rest).choose_spec.final outside
  subst t
  refine ⟨rPc, ?_⟩
  rw [rEq, State.setPc_mem, ← bObj]
  exact registered

/-- The builtin lookup records the resolver's returned live registration
pointer at the exact node-field address prepared by its caller. -/
theorem publish_node_registration {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    {node : Word}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x8a84c) (field : s.cpu.integer.reg 8 = node + 56)
    (edge : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) s t) :
    t.cpu.integer.pc = 0x8a850 ∧ read64 t.cpu.integer.mem (node + 56) = s.cpu.integer.reg 11 ∧
      (∀ x, 8 ≤ (x - (node + 56)).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  have fetched : Person.Orig.imgL.fetch 0x8a84c = some (.ordinary, 0x00b43023) := by
    rw [Person.Orig.fetchL]
    decide +kernel
  have current : img.fetch s.cpu.integer.pc = some (.ordinary, 0x00b43023) := by
    rw [pc]
    rcases image with rfl | rfl
    · exact fetched
    · exact (Person.ConvHot.hfetch _ (by decide) (by decide)).symm.trans fetched
  have notSys : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [current]
    decide
  have hardware := (LinuxProcess.hardware_projection notSys edge).1
  have effects := RV64MixedBlock.execInteger_of_bound current
    (show RV64Mixed.decodeFetched (.ordinary, 0x00b43023) =
      some (.integer (.store .sd 8 11 0)) by decide) hardware
  simp only [RV64Mixed.execInteger, NoCompiler.exec] at effects
  split at effects
  · have out := (Option.some.inj effects).symm
    have addr : ea s.cpu.integer 8 0 = node + 56 := by
      unfold ea
      rw [field, show (0 : BitVec 12).signExtend 64 = 0 by rfl]
      exact BitVec.add_zero _
    have mem : t.cpu.integer.mem = writeLE s.cpu.integer.mem (node + 56)
        (s.cpu.integer.reg 11).toNat 8 := by
      rw [out, State.setPc_mem, State.setPc_mem, State.setMem_mem, addr]
      rfl
    refine ⟨by rw [out, State.setPc_pc, pc]; rfl, ?_, ?_⟩
    · rw [mem]
      exact read64_writeLE_same _ _ _
    · intro x outside
      rw [mem]
      exact Shared.writeLE_other _ _ _ _ _ outside
  · cases effects

/-- The dispatcher loads this node field and then dereferences the linked
callback word. Preserve both read footprints across interpreter work. -/
def RegisteredNode (m : Mem) (node : Word) : Prop :=
  Registered m (read64 m (node + 56))

theorem RegisteredNode.transport {initial final : Mem} {node : Word}
    (linked : RegisteredNode initial node)
    (lifetime : ∀ i < 8, final (node + 56 + BitVec.ofNat 64 i) =
      initial (node + 56 + BitVec.ofNat 64 i))
    (callback : ∀ i < 8, let obj := read64 initial (node + 56)
      final (obj + 24 + BitVec.ofNat 64 i) = initial (obj + 24 + BitVec.ofNat 64 i)) :
    RegisteredNode final node := by
  unfold RegisteredNode at linked ⊢
  rw [preserves_saved_word lifetime]
  exact registered_frame linked callback

def DispatchPC (s : State) : Prop := inDom DispatcherCallback.domain s ∨ s.pc = 0x89f40

/-- A selected live registration transfers control to ConvEval and puts
the real dispatcher continuation in ra on either final ELF. -/
theorem dispatch_registered {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x89f34) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (registered : Registered s.cpu.integer.mem (s.cpu.integer.reg 26))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => DispatchPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x8b8f4 ∧ t.cpu.integer.reg 1 = 0x89f44 ∧ t.cpu.integer.exit = none := by
  obtain ⟨a, setup, rest⟩ := split_run
    (D := fun c : LinuxProcess.Config OS => inDom DispatcherCallback.domain c.cpu.integer)
    (fun _ h => Or.inl h) run
  have base := contiguous_aligned_process_run (n := 3)
    (bound_image image dispatcherCallback_bound) (by decide) (by decide +kernel) setup (by rw [pc]; decide)
  obtain ⟨callPc, active, _, fn⟩ := prefixAtExit base (dispatcher_callback pc live link)
    (fun u proved current =>
      (by decide : ¬ DispatcherCallback.domain.mem 0x89f40) (proved.1 ▸ current.1))
  obtain ⟨b, call, rest⟩ := take rest (Or.inr callPc)
  have invoked := ordinary_process_effect image callPc (raw := 0x000600e7)
    dispatcher_link_words.1 (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x000600e7) =
      some (.integer (.jalr 1 12 0)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x89f44).setPc 0x8b8f4)
    (by simp only [RV64Mixed.execInteger, callPc, fn.trans registered]; rfl) call
  have bPc : b.cpu.integer.pc = 0x8b8f4 := congrArg State.pc invoked
  have outside : ¬ DispatchPC b.cpu.integer := by
    intro active
    rcases active with h | h
    · exact (by decide : ¬ DispatcherCallback.domain.mem 0x8b8f4) (bPc ▸ h.1)
    · exact (by decide : (0x8b8f4 : Word) ≠ 0x89f40) (bPc.symm.trans h)
  have final := (Core.Run.toN rest).choose_spec.final outside
  subst t
  exact ⟨bPc, by rw [invoked, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)],
    by rw [invoked, State.setPc_exit, State.setReg_exit, active]⟩

namespace SelectedNode
open NoCompiler.Rel.Gen Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse

def code : Code := ⟨0x89ee8, #[0x038a3d03#32, 0x028d2503#32, 0x01951663#32, 0x030d0513#32, 0x0140006f#32, 0x000d8593#32, 0x0d100613#32, 0x00a66663#32, 0x21756533#32, 0x00053583#32, 0x04043983#32, 0x00098e63#32, 0x0009b503#32, 0x01053603#32, 0x00098513#32, 0x000600e7#32, 0x00050a93#32, 0x0080006f#32, 0x00000a93#32]⟩
def domain : Dom := [(0x89ee8, 60), (0x89f30, 4)]
def cuts : List (Word × Nat) := [(0x89f24, 1), (0x89f34, 1)]
def entry : Word := 0x89ee8
def fuel : Nat := 20
private def atProfiler : Gen.Replay :=
  .next 0x89f10 0x04043983 (.fork 0x89f14 0x00098e63
    (.next 0x89f30 0x00000a93 (.stop (some 0x89f34)))
    (.next 0x89f18 0x0009b503 (.next 0x89f1c 0x01053603
      (.next 0x89f20 0x00098513 (.stop (some 0x89f24))))))

private def getName : Gen.Replay := .next 0x89f0c 0x00053583 atProfiler

def tree : Gen.Replay :=
  .next 0x89ee8 0x038a3d03 (.next 0x89eec 0x028d2503
    (.fork 0x89ef0 0x01951663
      (.next 0x89efc 0x000d8593 (.next 0x89f00 0x0d100613
        (.fork 0x89f04 0x00a66663 atProfiler (.next 0x89f08 0x21756533 getName))))
      (.next 0x89ef4 0x030d0513 (.next 0x89ef8 0x0140006f getName))))


private def profilerMissing : Tm :=
  .br .beq (.ld .ld (.mvar 0) (.rop .add (.var 8) (.lit 64))) (.lit 0)

private def nodeRegistration : Tm := .ld .ld (.mvar 0) (.rop .add (.var 20) (.lit 56))

private def outs := (play code domain cuts fuel entry [] tree).getD []

private theorem replayChecked : (play code domain cuts fuel entry [] tree).isSome = true := by decide +kernel

private theorem exitsChecked :
    outs.all (fun o => o.1.mem == .mvar 0 && Gen.get o.1 26 == nodeRegistration &&
      Gen.get o.1 1 == .var 1 &&
      (o.1.pc == some 0x89f34 || o.2.contains (profilerMissing, false))) = true := by decide +kernel

private theorem no_profiler_replay {s t : State}
    (pc : s.pc = entry) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (absent : read64 s.mem (s.reg 8 + 64) = 0)
    (run : Core.Run (ReplaceCtxRV64.stepOf code) (inDom domain) s t) :
    t.pc = 0x89f34 ∧ t.exit = none ∧ t.reg 1 = s.reg 1 ∧ t.mem = s.mem ∧
      t.reg 26 = read64 s.mem (s.reg 20 + 56) := by
  have rep := Gen.entrySide_rep (M := mach code) 1 s entry pc live trivial
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨u, _, post, _, tail, _⟩ := applyPlan (fun _ _ h => h) replayChecked rep link
    (by simp [Path.Holds]) counted
    (Post := fun u => u.pc = 0x89f34 ∧ u.exit = none ∧ u.reg 1 = s.reg 1 ∧ u.mem = s.mem ∧
      u.reg 26 = read64 s.mem (s.reg 20 + 56))
    (fun o member hp v represented => by
      have checked := List.all_eq_true.mp exitsChecked o member
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at checked
      obtain ⟨⟨⟨memory, slot⟩, linkEq⟩, atEnd⟩ := checked
      have mem := represented.2.2.2.2.1
      rw [memory] at mem
      have data := represented.2.2.1 26 (by decide)
      rw [slot] at data
      have ra := represented.2.2.1 1 (by decide)
      rw [linkEq] at ra
      refine ⟨?_, represented.2.1, ra, mem, data⟩
      rcases atEnd with finished | nonnull
      · exact pc_of_output represented finished
      · have bad := hp _ nonnull
        change (read64 s.mem (s.reg 8 + 64) == (0 : Word)) = false at bad
        rw [absent] at bad
        contradiction)
  have endState : ¬ inDom domain u := fun active =>
    (by decide : ¬ domain.mem 0x89f34) (post.1 ▸ active.1)
  have final := tail.final endState
  subst t
  exact post

private def indices : List Nat := List.range 15 ++ [18]

private theorem staticCoverage (u : State) (active : inDom domain u) (alignedPc : aligned u.pc 4) :
    ∃ i successors, code.instr u.pc = some i ∧
      staticSuccs u.pc .ordinary (.integer i) = some successors ∧ ∀ p ∈ successors, aligned p 4 := by
  let d := (u.pc - code.base).toNat
  have regions : d < 60 ∨ (u.pc - 0x89f30).toNat < 4 := by
    simpa [Shared.Dom.mem, Shared.Region.mem, domain, code, d] using active.1
  have range : d < 60 ∨ (72 ≤ d ∧ d < 76) := by
    rcases regions with h | h
    · exact Or.inl h
    · right
      have eq : u.pc - code.base = (u.pc - 0x89f30) + 72 := by
        calc
          _ = (u.pc - code.base - (72 : Word)) + 72 := (BitVec.sub_add_cancel _ _).symm
          _ = _ := by rw [BitVec.sub_sub]; rfl
      unfold d
      rw [eq, BitVec.toNat_add]
      change 72 ≤ ((u.pc - 0x89f30).toNat + 72) % 2^64 ∧
        ((u.pc - 0x89f30).toNat + 72) % 2^64 < 76
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have multiple : d % 4 = 0 := by
    change u.pc.toNat % 4 = 0 at alignedPc
    unfold d code
    bv_omega
  have k : d / 4 ∈ indices := by
    simp only [indices, List.mem_append, List.mem_range, List.mem_singleton]
    omega
  have pc : u.pc = code.base + BitVec.ofNat 64 (4*(d/4)) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero multiple)]
    unfold d
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have checked : indices.all (alignedCodeRow code) = true := by decide +kernel
  have row := List.all_eq_true.mp checked _ k
  unfold alignedCodeRow at row
  simp only [Id.run] at row
  split at row
  · rename_i i instruction
    split at row
    · rename_i succ pcs
      exact ⟨i, succ, pc.symm ▸ instruction, pc.symm ▸ pcs,
        fun p h => of_decide_eq_true (List.all_eq_true.mp row p h)⟩
    · contradiction
  · contradiction

private theorem bindSelected : bound code := by
  have source : bindB Person.Orig.imgL code = true := by
    rw [ReplaceMixedElf.bindB_eq, Person.Orig.fetchL]
    decide +kernel
  refine ⟨source, ?_⟩
  rw [ReplaceMixedElf.bindB_eq] at source ⊢
  rw [ReplaceMixedElf.bindF_congr (g := Person.Orig.imgL.fetch), source]
  intro k hk
  let addr := code.base + BitVec.ofNat 64 (4*k)
  have unchanged : (List.range code.words.size).all (fun k =>
    let p := code.base + BitVec.ofNat 64 (4*k)
    decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
  have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
  exact (Person.ConvHot.hfetch addr safe.1 safe.2).symm

theorem process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (absent : read64 s.cpu.integer.mem (s.cpu.integer.reg 8 + 64) = 0)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x89f34 ∧ t.cpu.integer.exit = none ∧
      t.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧ t.cpu.integer.mem = s.cpu.integer.mem ∧
      t.cpu.integer.reg 26 = read64 s.cpu.integer.mem (s.cpu.integer.reg 20 + 56) :=
  no_profiler_replay pc live link absent
    (bound_aligned_process_run (bound_image image bindSelected) staticCoverage run (by rw [pc]; decide))

end SelectedNode

/-- On the actual no-profiler path, the dispatch target comes directly
from the selected runtime node's previously populated registration. -/
theorem dispatch_from_node {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = SelectedNode.entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (absent : read64 s.cpu.integer.mem (s.cpu.integer.reg 8 + 64) = 0)
    (registered : Registered s.cpu.integer.mem (read64 s.cpu.integer.mem (s.cpu.integer.reg 20 + 56)))
    (select : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom SelectedNode.domain c.cpu.integer ∨ DispatchPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x8b8f4 ∧ t.cpu.integer.reg 1 = 0x89f44 ∧ t.cpu.integer.exit = none := by
  obtain ⟨a, prefixRun, tail⟩ := split_run
    (D := fun c : LinuxProcess.Config OS => inDom SelectedNode.domain c.cpu.integer)
    (fun _ inside => Or.inl inside) select
  obtain ⟨go, alive, sameLink, mem, selected⟩ := SelectedNode.process image pc live link absent prefixRun
  have actual : Registered a.cpu.integer.mem (a.cpu.integer.reg 26) := by rwa [selected, mem]
  obtain ⟨b, call, rest⟩ := split_run
    (D := fun c : LinuxProcess.Config OS => DispatchPC c.cpu.integer) (fun _ h => Or.inr h) tail
  have outcome := dispatch_registered image go alive (by rwa [sameLink]) actual call
  have endState : ¬ (inDom SelectedNode.domain b.cpu.integer ∨ DispatchPC b.cpu.integer) := by
    intro active
    rcases active with h | h | h
    · exact (by decide : ¬ SelectedNode.domain.mem 0x8b8f4) (outcome.1 ▸ h.1)
    · exact (by decide : ¬ DispatcherCallback.domain.mem 0x8b8f4) (outcome.1 ▸ h.1)
    · exact (by decide : (0x8b8f4 : Word) ≠ 0x89f40) (outcome.1.symm.trans h)
  have final := (Core.Run.toN rest).choose_spec.final endState
  subst t
  exact outcome

#print axioms dispatch_from_node

/-- Consume the actual ConvEval save instructions after dispatcher entry. -/
theorem conv_save_process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s saved : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x8b8f4) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom ConvSave.domain c.cpu.integer) s saved) :
    SavedConv s.cpu.integer saved.cpu.integer := by
  have plain := contiguous_aligned_process_run (n := 3)
    (bound_image image convSave_bound) (by decide) (by decide +kernel) run (by rw [pc]; decide)
  exact prefixAtExit plain (conv_save pc live link) (fun u result active =>
    (by decide : ¬ ConvSave.domain.mem 0x8b900) (result.pc ▸ active.1))

def HotCallPC (s : State) : Prop := inDom ConvCallSetup.domain s ∨ s.pc = 0x8be14

/-- The actual ConvPerChannel edge preserves the save window through
the final outgoing argument setup. -/
theorem conv_call_setup_process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s hot : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x8bde0) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => HotCallPC c.cpu.integer) s hot) :
    HotCall s.cpu.integer hot.cpu.integer := by
  obtain ⟨a, setup, rest⟩ := split_run
    (D := fun c : LinuxProcess.Config OS => inDom ConvCallSetup.domain c.cpu.integer)
    (fun _ h => Or.inl h) run
  have base := contiguous_aligned_process_run (n := 13)
    (bound_image image convCallSetup_bound) (by decide) (by decide +kernel) setup (by rw [pc]; decide)
  have prep := prefixAtExit base (conv_call_setup pc live link) (fun t proved inside =>
    (by decide : ¬ ConvCallSetup.domain.mem 0x8be14) (proved.pc ▸ inside.1))
  obtain ⟨b, call, tail⟩ := take rest (Or.inr prep.pc)
  have effect := ordinary_process_effect image prep.pc (raw := 0x5d8080e7)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x5d8080e7) =
      some (.integer (.jalr 1 1 1496)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x8be18).setPc 0x8d3e8)
    (by simp only [RV64Mixed.execInteger, prep.pc, prep.link]; rfl) call
  have bPc : b.cpu.integer.pc = 0x8d3e8 := congrArg State.pc effect
  have outside : ¬ HotCallPC b.cpu.integer := by
    intro active
    rcases active with h | h
    · exact (by decide : ¬ ConvCallSetup.domain.mem 0x8d3e8) (bPc ▸ h.1)
    · exact (by decide : (0x8d3e8 : Word) ≠ 0x8be14) (bPc.symm.trans h)
  have final := (Core.Run.toN tail).choose_spec.final outside
  subst hot
  refine ⟨bPc, ?_, ?_, ?_, ?_⟩
  · rw [effect, State.setPc_exit, State.setReg_exit, prep.live]
  · rw [effect, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  · rw [effect, State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide), prep.sp]
  · intro i hi
    rw [effect, State.setPc_mem, State.setReg_mem, prep.frame i hi]

#print axioms conv_call_setup_process

/-- Feed the runtime tensor facts through the actual ConvEval prefix and
the outgoing call setup, so the caller's save window reaches ConvPerChannel. -/
theorem conv_prefix_to_hot_call {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s setup hot : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b900)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ConvEvalPrefix.domain c.cpu) s setup)
    (ordinaryTargets : ∀ {u v}, Core.Steps (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
        (fun c => ConvEvalPrefix.domain c.cpu) s u →
      ConvEvalPrefix.localPc u.cpu.integer →
      LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) u v →
      ConvEvalPrefix.domain v.cpu → ConvEvalPrefix.boundary v.cpu.integer)
    (tensor : ∀ {u}, Core.Steps (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
        (fun c => ConvEvalPrefix.domain c.cpu) s u →
      u.cpu.integer.pc = 0x909c8 → Nonempty (ConvEvalPrefix.ShapeEvidence u.cpu.integer))
    (quantized : ∀ {u}, Core.Steps (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
        (fun c => ConvEvalPrefix.domain c.cpu) s u →
      u.cpu.integer.pc = 0x8dd8c → u.cpu.integer.exit = none ∧
      aligned (u.cpu.integer.reg 1) 4 ∧ u.cpu.integer.reg 10 = u.cpu.integer.reg 2 + 192)
    (setupPc : setup.cpu.integer.pc = 0x8bde0) (setupLive : setup.cpu.integer.exit = none)
    (setupLink : aligned (setup.cpu.integer.reg 1) 4)
    (outgoing : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => HotCallPC c.cpu.integer) setup hot) :
    HotCall s.cpu.integer hot.cpu.integer := by
  have prefixFrame := ConvEvalPrefix.preserves_saved_caller image entry run ordinaryTargets tensor quantized
  have call := conv_call_setup_process image setupPc setupLive setupLink outgoing
  have frame := prefixFrame.trans ⟨call.sp, call.frame⟩
  exact ⟨call.pc, call.live, call.link, frame.1, frame.2⟩

#print axioms conv_prefix_to_hot_call

/-- Consume the actual ConvEval epilogue, at its final ret instruction. -/
theorem conv_restore_process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s restored : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x8be18) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom ConvRestore.domain c.cpu.integer) s restored) :
    RestoredConv s.cpu.integer restored.cpu.integer := by
  have plain := contiguous_aligned_process_run (n := 12)
    (bound_image image convRestore_bound) (by decide) (by decide +kernel) run (by rw [pc]; decide)
  exact prefixAtExit plain (conv_restore pc live link) (fun u result active =>
    (by decide : ¬ ConvRestore.domain.mem 0x8be48) (result.pc ▸ active.1))

/-- Save a dispatcher's actual link, carry it across the verified caller
prefix and typed convolution, then recover the link for the paired return. -/
theorem restore_dispatch_link {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {caller conv saved hot beforeRet ret : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : caller.cpu.integer.pc = 0x89f34) (live : caller.cpu.integer.exit = none)
    (link : aligned (caller.cpu.integer.reg 1) 4)
    (registered : Registered caller.cpu.integer.mem (caller.cpu.integer.reg 26))
    (dispatch : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => DispatchPC c.cpu.integer) caller conv)
    (save : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom ConvSave.domain c.cpu.integer) conv saved)
    (callerFrame : KeepsWindow saved.cpu.integer hot.cpu.integer)
    (convolution : KeepsWindow hot.cpu.integer beforeRet.cpu.integer)
    (retPc : beforeRet.cpu.integer.pc = 0x8be18)
    (retLive : beforeRet.cpu.integer.exit = none)
    (retLink : aligned (beforeRet.cpu.integer.reg 1) 4)
    (restore : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom ConvRestore.domain c.cpu.integer) beforeRet ret) :
    ret.cpu.integer.pc = 0x8be48 ∧ ret.cpu.integer.reg 1 = 0x89f44 ∧
      ret.cpu.integer.reg 8 = conv.cpu.integer.reg 8 ∧ ret.cpu.integer.reg 2 = conv.cpu.integer.reg 2 ∧
      ret.cpu.integer.reg 11 = beforeRet.cpu.integer.reg 11 := by
  obtain ⟨convPc, callerLink, convLive⟩ := dispatch_registered image pc live link registered dispatch
  have push := conv_save_process image convPc convLive (by rw [callerLink]; decide) save
  have pop := conv_restore_process image retPc retLive retLink restore
  have kept := callerFrame.trans convolution
  obtain ⟨ra, s0, sp⟩ := restored_from_saved push kept.1 kept.2 pop
  exact ⟨pop.pc, ra.trans callerLink, s0, sp, pop.a1⟩

#print axioms restore_dispatch_link
#print axioms register_conv_process
#print axioms publish_node_registration
#print axioms dispatch_registered

end PersonScan.DispatchProcess
