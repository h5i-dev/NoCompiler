import Person.Program.Tensor.EvalPrefix
open NoCompiler.ISA.RV64.Rel

namespace Person.Program.Dispatch.Process

open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Program.Caller.Plans Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

private theorem bound_image {img : NoCompiler.ISA.RV64.Mixed.Image} {code : Code}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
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
theorem register_conv_process_effect {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b8d0) (live : s.cpu.integer.exit = none)
    (alignedLink : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => RegistrationPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x8b8e8 ∧ Registered t.cpu.integer.mem (s.cpu.integer.reg 10) ∧
      t.cpu.integer.exit = none ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      ∀ x, 56 ≤ (x - s.cpu.integer.reg 10).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x := by
  obtain ⟨a, setup, rest⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => inDom RegisterConv.domain c.cpu.integer)
    (fun _ h => Or.inl h) run
  have base := contiguous_aligned_process_run (n := 5)
    (bound_image image registerConv_bound) (by decide) (by decide +kernel) setup (by rw [entry]; decide)
  obtain ⟨atCall, aLive, ra, obj, callback, aSp, aMem⟩ := prefixAtExit base (register_conv_effect entry live alignedLink)
    (fun u proved active =>
      (by decide : ¬ RegisterConv.domain.mem 0x8b8e4) (proved.1 ▸ active.1))
  obtain ⟨b, enters, rest⟩ := take rest (Or.inr (Or.inl atCall))
  have bEq := ordinary_process_effect image atCall (raw := 0x07c080e7)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x07c080e7) =
      some (.integer (.jalr 1 1 124)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x8b8e8).setPc 0x9095c)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, atCall, ra]; rfl) enters
  have bPc : b.cpu.integer.pc = 0x9095c := congrArg State.pc bEq
  have bLive : b.cpu.integer.exit = none := by
    rw [bEq, State.setPc_exit, State.setReg_exit, aLive]
  have bLink : b.cpu.integer.reg 1 = 0x8b8e8 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  have bObj : b.cpu.integer.reg 10 = s.cpu.integer.reg 10 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide), obj]
  have bFn : b.cpu.integer.reg 13 = 0x8b8f4 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 13 (by decide), callback]
  have bSp : b.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide), aSp]
  have bMem : b.cpu.integer.mem = s.cpu.integer.mem := by
    rw [bEq, State.setPc_mem, State.setReg_mem, aMem]
  obtain ⟨c, writes, rest⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => inDom StoreCallback.domain c.cpu.integer)
    (fun _ h => Or.inr (Or.inr (Or.inl h))) rest
  have writeRun := contiguous_aligned_process_run (n := 7)
    (bound_image image storeCallback_bound) (by decide) (by decide +kernel) writes (by rw [bPc]; decide)
  obtain ⟨cPc, cLive, cRa, registered, cSp, cFrame⟩ := prefixAtExit writeRun
    (store_callback_effect bPc bLive (by rw [bLink]; decide) bFn)
    (fun u proved active =>
      (by decide : ¬ StoreCallback.domain.mem 0x90978) (proved.1 ▸ active.1))
  obtain ⟨r, returns, rest⟩ := take rest (Or.inr (Or.inr (Or.inr cPc)))
  have rEq := ordinary_process_effect image cPc (raw := 0x00008067)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00008067) =
      some (.integer (.jalr 0 1 0)) by decide) (by decide)
    (endState := c.cpu.integer.setPc 0x8b8e8)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, cRa, bLink, NoCompiler.ISA.RV64.Lowering.setReg_zero]; rfl) returns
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
  refine ⟨rPc, ?_, ?_, ?_, ?_⟩
  · rw [rEq, State.setPc_mem, ← bObj]
    exact registered
  · rw [rEq, State.setPc_exit, cLive]
  · rw [rEq, State.setPc_reg, cSp, bSp]
  · intro x outside
    rw [rEq, State.setPc_mem, ← bMem]
    exact cFrame x (by rwa [bObj])

theorem register_conv_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b8d0) (live : s.cpu.integer.exit = none)
    (alignedLink : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => RegistrationPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x8b8e8 ∧ Registered t.cpu.integer.mem (s.cpu.integer.reg 10) := by
  obtain ⟨entry, registered, _, _, _⟩ := register_conv_process_effect image entry live alignedLink run
  exact ⟨entry, registered⟩

#print axioms register_conv_process_effect

def RegistrationReturnPC (s : State) : Prop := s.pc ∈ ([0x8b8e8, 0x8b8ec, 0x8b8f0] : List Word)

/-- Consume the constructor's verified installation and its actual return.
The callback word lies in the caller's temporary record, away from the saved link. -/
theorem register_conv_returns {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b8d0) (live : s.cpu.integer.exit = none)
    (link : s.cpu.integer.reg 1 = 0x836ac)
    (object : s.cpu.integer.reg 10 = s.cpu.integer.reg 2 + 16)
    (saveAligned : aligned (s.cpu.integer.reg 2 + 8) 8)
    (savedLink : loadVal .ld s.cpu.integer.mem (s.cpu.integer.reg 2 + 8) = 0x836ac)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => RegistrationPC c.cpu.integer ∨ RegistrationReturnPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x836ac ∧ t.cpu.integer.exit = none ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 + 16 ∧ Registered t.cpu.integer.mem (t.cpu.integer.reg 2) ∧
      ∀ x, 56 ≤ (x - t.cpu.integer.reg 2).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x := by
  obtain ⟨a, installed, rest⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => RegistrationPC c.cpu.integer) (fun _ h => Or.inl h) run
  obtain ⟨aPc, known, aLive, aSp, frame⟩ :=
    register_conv_process_effect image entry live (by rw [link]; decide) installed
  have restoreAddress : aligned (a.cpu.integer.reg 2 + 8) 8 := aSp.symm ▸ saveAligned
  have restoredLink : loadVal .ld a.cpu.integer.mem (a.cpu.integer.reg 2 + 8) = 0x836ac := by
    rw [aSp, ← savedLink]
    apply loadVal_congr
    apply Machine.readLE_congr
    intro j hj
    change j < 8 at hj
    apply frame
    rw [object]
    have size : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)]
    have offset : s.cpu.integer.reg 2 + 8 + BitVec.ofNat 64 j - (s.cpu.integer.reg 2 + 16) =
        BitVec.ofNat 64 j - 8 := by bv_omega
    rw [offset, BitVec.toNat_sub, size]
    change 56 ≤ (2^64 - 8 + j) % 2^64
    rw [Nat.mod_eq_of_lt (by omega : 2^64 - 8 + j < 2^64)]
    omega
  obtain ⟨b, load, rest⟩ := take rest (Or.inr (by unfold RegistrationReturnPC; rw [aPc]; decide))
  have bEq := ordinary_process_effect image aPc (raw := 0x00813083)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00813083) =
      some (.integer (.load .ld 1 2 8)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x836ac).setPc 0x8b8ec)
    (by
      simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, aPc]
      have align : aligned (ea a.cpu.integer 2 8) LdOp.ld.width := restoreAddress
      rw [ite_eq_left align]
      change some ((a.cpu.integer.setReg 1
        (loadVal .ld a.cpu.integer.mem (a.cpu.integer.reg 2 + 8))).setPc 0x8b8ec) = _
      rw [restoredLink]) load
  have bPc : b.cpu.integer.pc = 0x8b8ec := congrArg State.pc bEq
  obtain ⟨c, pop, rest⟩ := take rest (Or.inr (by unfold RegistrationReturnPC; rw [bPc]; decide))
  have cEq := ordinary_process_effect image bPc (raw := 0x01010113)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x01010113) =
      some (.integer (.iop .addi 2 2 16)) by decide) (by decide)
    (endState := (b.cpu.integer.setReg 2 (b.cpu.integer.reg 2 + 16)).setPc 0x8b8f0)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, bPc]; rfl) pop
  have cPc : c.cpu.integer.pc = 0x8b8f0 := congrArg State.pc cEq
  have cLink : c.cpu.integer.reg 1 = 0x836ac := by
    rw [cEq, State.setPc_reg, State.reg_setReg_other _ 2 _ 1 (by decide),
      bEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  obtain ⟨d, ret, tail⟩ := take rest (Or.inr (by unfold RegistrationReturnPC; rw [cPc]; decide))
  have dEq := ordinary_process_effect image cPc (raw := 0x00008067)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00008067) =
      some (.integer (.jalr 0 1 0)) by decide) (by decide)
    (endState := c.cpu.integer.setPc 0x836ac)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, cPc, cLink, NoCompiler.ISA.RV64.Lowering.setReg_zero]; rfl) ret
  have dPc : d.cpu.integer.pc = 0x836ac := congrArg State.pc dEq
  have outside : ¬ (RegistrationPC d.cpu.integer ∨ RegistrationReturnPC d.cpu.integer) := by
    intro h
    rcases h with interior | done
    · rcases interior with h | h | h | h
      · exact (by decide : ¬ RegisterConv.domain.mem 0x836ac) (dPc ▸ h.1)
      · exact (by decide : (0x836ac : Word) ≠ 0x8b8e4) (dPc.symm.trans h)
      · exact (by decide : ¬ StoreCallback.domain.mem 0x836ac) (dPc ▸ h.1)
      · exact (by decide : (0x836ac : Word) ≠ 0x90978) (dPc.symm.trans h)
    · exact (by decide : (0x836ac : Word) ∉ ([0x8b8e8, 0x8b8ec, 0x8b8f0] : List Word)) (dPc ▸ done)
  have final := (Core.Run.toN tail).choose_spec.final outside
  subst t
  have dSp : d.cpu.integer.reg 2 = s.cpu.integer.reg 2 + 16 := by
    rw [dEq, State.setPc_reg, cEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide),
      bEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide), aSp]
  have dMem : d.cpu.integer.mem = a.cpu.integer.mem := by
    rw [dEq, State.setPc_mem, cEq, State.setPc_mem, State.setReg_mem,
      bEq, State.setPc_mem, State.setReg_mem]
  refine ⟨dPc, ?_, dSp, ?_, ?_⟩
  · rw [dEq, State.setPc_exit, cEq, State.setPc_exit, State.setReg_exit,
      bEq, State.setPc_exit, State.setReg_exit, aLive]
  · exact dMem.symm ▸ (object.trans dSp.symm ▸ known)
  · intro x far
    exact (congrFun dMem x).trans (frame x ((object.trans dSp.symm).symm ▸ far))

#print axioms register_conv_returns

namespace RegisterTemp
open NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse

def code : Code := ⟨0x8b8b8, #[0xff010113#32, 0x00113423#32, 0x0008e5b7#32,
  0xe4858593#32, 0x0008e637#32, 0x16c60613#32]⟩

def domain : Dom := [(0x8b8b8, 24)]

private def cuts : List (Word × Nat) := [(0x8b8d0, 1)]

private def tree : Gen.Replay :=
  .next 0x8b8b8 0xff010113 (.next 0x8b8bc 0x00113423 (.next 0x8b8c0 0x0008e5b7
    (.next 0x8b8c4 0xe4858593 (.next 0x8b8c8 0x0008e637 (.next 0x8b8cc 0x16c60613
      (.stop (some 0x8b8d0)))))))

private theorem binding : bound code := by
  have left : bindB Person.Program.Original.imgL code = true := by rw [bindB_eq, Person.Program.Original.fetchL]; decide +kernel
  refine ⟨left, ?_⟩
  rw [bindB_eq] at left ⊢
  rw [bindF_congr (g := Person.Program.Original.imgL.fetch), left]
  intro k hk
  have valid : (List.range code.words.size).all (fun k =>
    let pc := code.base + BitVec.ofNat 64 (4*k)
    decide (¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc)) = true := by decide
  have facts := of_decide_eq_true (List.all_eq_true.mp valid _ (List.mem_range.mpr hk))
  exact (Person.ConvHot.hfetch _ facts.1 facts.2).symm

private def stack : Tm := .rop .add (.var 2) (.lit (-16))

private def memory : Tm := .st 8 (.mvar 0) (.rop .add (.var 2) (.lit (-8))) (.var 1)

structure Saved (s t : State) : Prop where
  pc : t.pc = 0x8b8d0
  live : t.exit = none
  link : t.reg 1 = s.reg 1
  sp : t.reg 2 = s.reg 2 - 16
  obj : t.reg 10 = s.reg 10
  mem : t.mem = writeLE s.mem (s.reg 2 - 8) (s.reg 1).toNat 8

theorem process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b8b8) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s t) :
    Saved s.cpu.integer t.cpu.integer := by
  have plain := contiguous_aligned_process_run (n := 6)
    (bound_image image binding) (by decide) (by decide +kernel) run (by rw [entry]; decide)
  have rep := Gen.entrySide_rep (M := mach code) 1 s.cpu.integer 0x8b8b8 entry live trivial
  obtain ⟨_, n⟩ := Core.Run.toN plain
  have output : ((play code domain cuts 6 0x8b8b8 [] tree).getD []).all (fun o =>
      o.1.pc == some 0x8b8d0 && Gen.get o.1 1 == .var 1 && Gen.get o.1 2 == stack &&
      Gen.get o.1 10 == .var 10 && o.1.mem == memory) = true := by decide +kernel
  obtain ⟨u, _, result, _, tail, _⟩ := applyPlan (fun _ _ h => h)
    (full := code) (slice := code) (D := domain) (cuts := cuts) (entry := 0x8b8b8) (seed := [])
    (fuel := 6) (tree := tree) (by decide +kernel) rep link (by simp [Path.Holds]) n
    (Post := Saved s.cpu.integer)
    (fun o member _ v represented => by
      have cert := List.all_eq_true.mp output o member
      simp only [Bool.and_eq_true, beq_iff_eq] at cert
      obtain ⟨⟨⟨⟨pc, ra⟩, sp⟩, obj⟩, mem⟩ := cert
      have keepRa := represented.2.2.1 1 (by decide)
      have keepSp := represented.2.2.1 2 (by decide)
      have keepObj := represented.2.2.1 10 (by decide)
      have keepMem := represented.2.2.2.2.1
      rw [ra] at keepRa
      rw [sp] at keepSp
      rw [obj] at keepObj
      rw [mem] at keepMem
      change v.reg 2 = s.cpu.integer.reg 2 + (-16 : Word) at keepSp
      change v.mem = writeLE s.cpu.integer.mem (s.cpu.integer.reg 2 + (-8 : Word))
        (s.cpu.integer.reg 1).toNat 8 at keepMem
      rw [← BitVec.sub_eq_add_neg] at keepSp keepMem
      exact ⟨pc_of_output represented pc, represented.2.1, keepRa, keepSp, keepObj, keepMem⟩)
  have outside : ¬ inDom domain u := fun h => (by decide : ¬ domain.mem 0x8b8d0) (result.pc ▸ h.1)
  rw [tail.final outside]
  exact result

end RegisterTemp

/-- The Conv2D constructor consumes its whole actual invocation, from its
entry through the linked RegisterOp and back to the test resolver. -/
theorem register_conv_temp {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b8b8) (live : s.cpu.integer.exit = none)
    (link : s.cpu.integer.reg 1 = 0x836ac)
    (object : s.cpu.integer.reg 10 = s.cpu.integer.reg 2)
    (alignedSave : aligned (s.cpu.integer.reg 2 - 8) 8)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom RegisterTemp.domain c.cpu.integer ∨
        (RegistrationPC c.cpu.integer ∨ RegistrationReturnPC c.cpu.integer)) s t) :
    t.cpu.integer.pc = 0x836ac ∧ t.cpu.integer.exit = none ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ Registered t.cpu.integer.mem (s.cpu.integer.reg 2) ∧
      ∀ x, 56 ≤ (x - s.cpu.integer.reg 2).toNat → 8 ≤ (x - (s.cpu.integer.reg 2 - 8)).toNat →
        t.cpu.integer.mem x = s.cpu.integer.mem x := by
  obtain ⟨a, prep, rest⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => inDom RegisterTemp.domain c.cpu.integer)
    (fun _ h => Or.inl h) run
  have saved := RegisterTemp.process image entry live (by rw [link]; decide) prep
  have slot : a.cpu.integer.reg 2 + 8 = s.cpu.integer.reg 2 - 8 := by
    rw [saved.sp]
    bv_omega
  have stack : a.cpu.integer.reg 2 + 16 = s.cpu.integer.reg 2 := by
    rw [saved.sp]
    exact BitVec.sub_add_cancel _ _
  have read : loadVal .ld a.cpu.integer.mem (a.cpu.integer.reg 2 + 8) = 0x836ac := by
    rw [slot, saved.mem, ← link]
    change read64 (writeLE s.cpu.integer.mem (s.cpu.integer.reg 2 - 8)
      (s.cpu.integer.reg 1).toNat 8) (s.cpu.integer.reg 2 - 8) = _
    exact read64_writeLE_same _ _ _
  obtain ⟨b, call, tail⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => RegistrationPC c.cpu.integer ∨ RegistrationReturnPC c.cpu.integer)
    (fun _ h => Or.inr h) rest
  obtain ⟨bPc, bLive, bSp, cb, frame⟩ := register_conv_returns image saved.pc saved.live
    (saved.link.trans link) (saved.obj.trans (object.trans stack.symm)) (slot.symm ▸ alignedSave) read call
  have outside : ¬ (inDom RegisterTemp.domain b.cpu.integer ∨
      (RegistrationPC b.cpu.integer ∨ RegistrationReturnPC b.cpu.integer)) := by
    intro active
    rcases active with setup | (inside | returned)
    · exact (by decide : ¬ RegisterTemp.domain.mem 0x836ac) (bPc ▸ setup.1)
    · rcases inside with h | h | h | h
      · exact (by decide : ¬ RegisterConv.domain.mem 0x836ac) (bPc ▸ h.1)
      · exact (by decide : (0x836ac : Word) ≠ 0x8b8e4) (bPc.symm.trans h)
      · exact (by decide : ¬ StoreCallback.domain.mem 0x836ac) (bPc ▸ h.1)
      · exact (by decide : (0x836ac : Word) ≠ 0x90978) (bPc.symm.trans h)
    · exact (by decide : (0x836ac : Word) ∉ ([0x8b8e8, 0x8b8ec, 0x8b8f0] : List Word)) (bPc ▸ returned)
  have final := (Core.Run.toN tail).choose_spec.final outside
  subst t
  have bSp' := bSp.trans stack
  refine ⟨bPc, bLive, bSp', ?_, ?_⟩
  · rwa [bSp'] at cb
  · intro x outsideTemp outsideSave
    rw [frame x (by rwa [bSp']), saved.mem]
    exact Machine.writeLE_other _ _ _ _ _ outsideSave

#print axioms register_conv_temp

private def ConstructorCallerPC (s : State) : Prop :=
  s.pc ∈ ([0x836a0, 0x836a4, 0x836a8] : List Word)

private theorem constructor_call {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x836a0) (live : s.cpu.integer.exit = none)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ConstructorCallerPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x8b8b8 ∧ t.cpu.integer.exit = none ∧
      t.cpu.integer.reg 1 = 0x836ac ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      t.cpu.integer.reg 10 = t.cpu.integer.reg 2 ∧ t.cpu.integer.mem = s.cpu.integer.mem := by
  obtain ⟨a, move, rest⟩ := take run (by unfold ConstructorCallerPC; rw [pc]; decide)
  have aEq := ordinary_process_effect image pc (raw := 0x00010513)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00010513) =
      some (.integer (.iop .addi 10 2 0)) by decide) (by decide)
    (endState := (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2)).setPc 0x836a4)
    (by
      simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, pc]
      rw [show evalI .addi (s.cpu.integer.reg 2) ((0 : BitVec 12).signExtend 64) =
        s.cpu.integer.reg 2 from BitVec.add_zero _]
      rfl) move
  have aPc : a.cpu.integer.pc = 0x836a4 := congrArg State.pc aEq
  obtain ⟨b, ins, rest⟩ := take rest (by unfold ConstructorCallerPC; rw [aPc]; decide)
  have bEq := ordinary_process_effect image aPc (raw := 0x00008097)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00008097) =
      some (.integer (.auipc 1 8)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x8b6a4).setPc 0x836a8)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, aPc]; rfl) ins
  have bPc : b.cpu.integer.pc = 0x836a8 := congrArg State.pc bEq
  have bLink : b.cpu.integer.reg 1 = 0x8b6a4 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  obtain ⟨c, enter, rest⟩ := take rest (by unfold ConstructorCallerPC; rw [bPc]; decide)
  have cEq := ordinary_process_effect image bPc (raw := 0x214080e7)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x214080e7) =
      some (.integer (.jalr 1 1 532)) by decide) (by decide)
    (endState := (b.cpu.integer.setReg 1 0x836ac).setPc 0x8b8b8)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, bPc, bLink]; rfl) enter
  have cPc : c.cpu.integer.pc = 0x8b8b8 := congrArg State.pc cEq
  have outside : ¬ ConstructorCallerPC c.cpu.integer := by unfold ConstructorCallerPC; rw [cPc]; decide
  have done := (Core.Run.toN rest).choose_spec.final outside
  subst t
  have cSp : c.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by
    rw [cEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide),
      bEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide),
      aEq, State.setPc_reg, State.reg_setReg_other _ 10 _ 2 (by decide)]
  refine ⟨cPc, ?_, ?_, cSp, ?_, ?_⟩
  · rw [cEq, State.setPc_exit, State.setReg_exit, bEq, State.setPc_exit, State.setReg_exit,
      aEq, State.setPc_exit, State.setReg_exit, live]
  · rw [cEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  · rw [cSp, cEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide),
      bEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide),
      aEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  · rw [cEq, State.setPc_mem, State.setReg_mem, bEq, State.setPc_mem,
      State.setReg_mem, aEq, State.setPc_mem, State.setReg_mem]

def ResolverConstructorPC (s : State) : Prop :=
  ConstructorCallerPC s ∨ (inDom RegisterTemp.domain s ∨ (RegistrationPC s ∨ RegistrationReturnPC s))

/-- Register_CONV_2D establishes callback provenance in the actual test
frame, with only the temporary record and its eight-byte call save slot changed. -/
theorem prepare_conv_registration {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x836a0) (live : s.cpu.integer.exit = none)
    (alignedSave : aligned (s.cpu.integer.reg 2 - 8) 8)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ResolverConstructorPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x836ac ∧ t.cpu.integer.exit = none ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ Registered t.cpu.integer.mem (s.cpu.integer.reg 2) ∧
      ∀ x, 56 ≤ (x - s.cpu.integer.reg 2).toNat → 8 ≤ (x - (s.cpu.integer.reg 2 - 8)).toNat →
        t.cpu.integer.mem x = s.cpu.integer.mem x := by
  obtain ⟨a, call, rest⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => ConstructorCallerPC c.cpu.integer) (fun _ h => Or.inl h) run
  obtain ⟨aPc, aLive, link, stack, obj, mem⟩ := constructor_call image pc live call
  obtain ⟨b, body, tail⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => inDom RegisterTemp.domain c.cpu.integer ∨
      (RegistrationPC c.cpu.integer ∨ RegistrationReturnPC c.cpu.integer))
    (fun _ h => Or.inr h) rest
  obtain ⟨bPc, bLive, bSp, registered, frame⟩ := register_conv_temp image aPc aLive link obj
    (by rwa [stack]) body
  have outside : ¬ ResolverConstructorPC b.cpu.integer := by
    intro active
    rcases active with caller | setup | interior | returned
    · exact (by decide : (0x836ac : Word) ∉ ([0x836a0, 0x836a4, 0x836a8] : List Word)) (bPc ▸ caller)
    · exact (by decide : ¬ RegisterTemp.domain.mem 0x836ac) (bPc ▸ setup.1)
    · rcases interior with h | h | h | h
      · exact (by decide : ¬ RegisterConv.domain.mem 0x836ac) (bPc ▸ h.1)
      · exact (by decide : (0x836ac : Word) ≠ 0x8b8e4) (bPc.symm.trans h)
      · exact (by decide : ¬ StoreCallback.domain.mem 0x836ac) (bPc ▸ h.1)
      · exact (by decide : (0x836ac : Word) ≠ 0x90978) (bPc.symm.trans h)
    · exact (by decide : (0x836ac : Word) ∉ ([0x8b8e8, 0x8b8ec, 0x8b8f0] : List Word)) (bPc ▸ returned)
  have finish := (Core.Run.toN tail).choose_spec.final outside
  subst t
  rw [stack] at registered frame
  rw [mem] at frame
  exact ⟨bPc, bLive, bSp.trans stack, registered, frame⟩

#print axioms prepare_conv_registration

/-- The builtin lookup records the resolver's returned live registration
pointer at the exact node-field address prepared by its caller. -/
theorem publish_node_registration {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {node : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x8a84c) (field : s.cpu.integer.reg 8 = node + 56)
    (edge : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    t.cpu.integer.pc = 0x8a850 ∧ read64 t.cpu.integer.mem (node + 56) = s.cpu.integer.reg 11 ∧
      (∀ x, 8 ≤ (x - (node + 56)).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  have fetched : Person.Program.Original.imgL.fetch 0x8a84c = some (.ordinary, 0x00b43023) := by
    rw [Person.Program.Original.fetchL]
    decide +kernel
  have current : img.fetch s.cpu.integer.pc = some (.ordinary, 0x00b43023) := by
    rw [pc]
    rcases image with rfl | rfl
    · exact fetched
    · exact (Person.ConvHot.hfetch _ (by decide) (by decide)).symm.trans fetched
  have notSys : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [current]
    decide
  have hardware := (NoCompiler.Deployment.Linux.hardware_projection notSys edge).1
  have effects := NoCompiler.ISA.RV64.Rel.MixedBlock.execInteger_of_bound current
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00b43023) =
      some (.integer (.store .sd 8 11 0)) by decide) hardware
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec] at effects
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
      exact Machine.writeLE_other _ _ _ _ _ outside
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
theorem dispatch_registered {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x89f34) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (registered : Registered s.cpu.integer.mem (s.cpu.integer.reg 26))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => DispatchPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x8b8f4 ∧ t.cpu.integer.reg 1 = 0x89f44 ∧ t.cpu.integer.exit = none := by
  obtain ⟨a, setup, rest⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => inDom DispatcherCallback.domain c.cpu.integer)
    (fun _ h => Or.inl h) run
  have base := contiguous_aligned_process_run (n := 3)
    (bound_image image dispatcherCallback_bound) (by decide) (by decide +kernel) setup (by rw [pc]; decide)
  obtain ⟨callPc, active, _, fn⟩ := prefixAtExit base (dispatcher_callback pc live link)
    (fun u proved current =>
      (by decide : ¬ DispatcherCallback.domain.mem 0x89f40) (proved.1 ▸ current.1))
  obtain ⟨b, call, rest⟩ := take rest (Or.inr callPc)
  have invoked := ordinary_process_effect image callPc (raw := 0x000600e7)
    dispatcher_link_words.1 (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x000600e7) =
      some (.integer (.jalr 1 12 0)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x89f44).setPc 0x8b8f4)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, callPc, fn.trans registered]; rfl) call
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
open NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse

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
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) s t) :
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
    simpa [Machine.Dom.mem, Machine.Region.mem, domain, code, d] using active.1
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
  have source : bindB Person.Program.Original.imgL code = true := by
    rw [NoCompiler.Deployment.RV64.Elf.bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  refine ⟨source, ?_⟩
  rw [NoCompiler.Deployment.RV64.Elf.bindB_eq] at source ⊢
  rw [NoCompiler.Deployment.RV64.Elf.bindF_congr (g := Person.Program.Original.imgL.fetch), source]
  intro k hk
  let addr := code.base + BitVec.ofNat 64 (4*k)
  have unchanged : (List.range code.words.size).all (fun k =>
    let p := code.base + BitVec.ofNat 64 (4*k)
    decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
  have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
  exact (Person.ConvHot.hfetch addr safe.1 safe.2).symm

theorem process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (absent : read64 s.cpu.integer.mem (s.cpu.integer.reg 8 + 64) = 0)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x89f34 ∧ t.cpu.integer.exit = none ∧
      t.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧ t.cpu.integer.mem = s.cpu.integer.mem ∧
      t.cpu.integer.reg 26 = read64 s.cpu.integer.mem (s.cpu.integer.reg 20 + 56) :=
  no_profiler_replay pc live link absent
    (bound_aligned_process_run (bound_image image bindSelected) staticCoverage run (by rw [pc]; decide))

end SelectedNode

/-- On the actual no-profiler path, the dispatch target comes directly
from the selected runtime node's previously populated registration. -/
theorem dispatch_from_node {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = SelectedNode.entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (absent : read64 s.cpu.integer.mem (s.cpu.integer.reg 8 + 64) = 0)
    (registered : Registered s.cpu.integer.mem (read64 s.cpu.integer.mem (s.cpu.integer.reg 20 + 56)))
    (select : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom SelectedNode.domain c.cpu.integer ∨ DispatchPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x8b8f4 ∧ t.cpu.integer.reg 1 = 0x89f44 ∧ t.cpu.integer.exit = none := by
  obtain ⟨a, prefixRun, tail⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => inDom SelectedNode.domain c.cpu.integer)
    (fun _ inside => Or.inl inside) select
  obtain ⟨go, alive, sameLink, mem, selected⟩ := SelectedNode.process image pc live link absent prefixRun
  have actual : Registered a.cpu.integer.mem (a.cpu.integer.reg 26) := by rwa [selected, mem]
  obtain ⟨b, call, rest⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => DispatchPC c.cpu.integer) (fun _ h => Or.inr h) tail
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
theorem conv_save_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s saved : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x8b8f4) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom ConvSave.domain c.cpu.integer) s saved) :
    SavedConv s.cpu.integer saved.cpu.integer := by
  have plain := contiguous_aligned_process_run (n := 3)
    (bound_image image convSave_bound) (by decide) (by decide +kernel) run (by rw [pc]; decide)
  exact prefixAtExit plain (conv_save pc live link) (fun u result active =>
    (by decide : ¬ ConvSave.domain.mem 0x8b900) (result.pc ▸ active.1))

def HotCallPC (s : State) : Prop := inDom ConvCallSetup.domain s ∨ s.pc = 0x8be14

/-- The actual ConvPerChannel edge preserves the save window through
the final outgoing argument setup. -/
theorem conv_call_setup_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s hot : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x8bde0) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => HotCallPC c.cpu.integer) s hot) :
    HotCall s.cpu.integer hot.cpu.integer := by
  obtain ⟨a, setup, rest⟩ := split_run
    (D := fun c : NoCompiler.Deployment.Linux.Config OS => inDom ConvCallSetup.domain c.cpu.integer)
    (fun _ h => Or.inl h) run
  have base := contiguous_aligned_process_run (n := 13)
    (bound_image image convCallSetup_bound) (by decide) (by decide +kernel) setup (by rw [pc]; decide)
  have prep := prefixAtExit base (conv_call_setup pc live link) (fun t proved inside =>
    (by decide : ¬ ConvCallSetup.domain.mem 0x8be14) (proved.pc ▸ inside.1))
  obtain ⟨b, call, tail⟩ := take rest (Or.inr prep.pc)
  have effect := ordinary_process_effect image prep.pc (raw := 0x5d8080e7)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x5d8080e7) =
      some (.integer (.jalr 1 1 1496)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x8be18).setPc 0x8d3e8)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, prep.pc, prep.link]; rfl) call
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
theorem conv_prefix_to_hot_call {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s setup hot : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b900)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => Person.Program.Tensor.EvalPrefix.domain c.cpu) s setup)
    (ordinaryTargets : ∀ {u v}, Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => Person.Program.Tensor.EvalPrefix.domain c.cpu) s u →
      Person.Program.Tensor.EvalPrefix.localPc u.cpu.integer →
      NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) u v →
      Person.Program.Tensor.EvalPrefix.domain v.cpu → Person.Program.Tensor.EvalPrefix.boundary v.cpu.integer)
    (tensor : ∀ {u}, Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => Person.Program.Tensor.EvalPrefix.domain c.cpu) s u →
      u.cpu.integer.pc = 0x909c8 → Nonempty (Person.Program.Tensor.EvalPrefix.ShapeEvidence u.cpu.integer))
    (quantized : ∀ {u}, Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => Person.Program.Tensor.EvalPrefix.domain c.cpu) s u →
      u.cpu.integer.pc = 0x8dd8c → u.cpu.integer.exit = none ∧
      aligned (u.cpu.integer.reg 1) 4 ∧ u.cpu.integer.reg 10 = u.cpu.integer.reg 2 + 192)
    (setupPc : setup.cpu.integer.pc = 0x8bde0) (setupLive : setup.cpu.integer.exit = none)
    (setupLink : aligned (setup.cpu.integer.reg 1) 4)
    (outgoing : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => HotCallPC c.cpu.integer) setup hot) :
    HotCall s.cpu.integer hot.cpu.integer := by
  have prefixFrame := Person.Program.Tensor.EvalPrefix.preserves_saved_caller image entry run ordinaryTargets tensor quantized
  have call := conv_call_setup_process image setupPc setupLive setupLink outgoing
  have frame := prefixFrame.trans ⟨call.sp, call.frame⟩
  exact ⟨call.pc, call.live, call.link, frame.1, frame.2⟩

#print axioms conv_prefix_to_hot_call

/-- Consume the actual ConvEval epilogue, at its final ret instruction. -/
theorem conv_restore_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s restored : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x8be18) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom ConvRestore.domain c.cpu.integer) s restored) :
    RestoredConv s.cpu.integer restored.cpu.integer := by
  have plain := contiguous_aligned_process_run (n := 12)
    (bound_image image convRestore_bound) (by decide) (by decide +kernel) run (by rw [pc]; decide)
  exact prefixAtExit plain (conv_restore pc live link) (fun u result active =>
    (by decide : ¬ ConvRestore.domain.mem 0x8be48) (result.pc ▸ active.1))

/-- The checked convolution frame transports the actual hot-entry save
words into the shared epilogue and its dispatcher return instruction. -/
theorem restored_hot_words {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {hot beforeRet ret : NoCompiler.Deployment.Linux.Config OS} {object : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (savedLink : read64 hot.cpu.integer.mem (hot.cpu.integer.reg 2 + 312) = 0x89f44)
    (savedObject : read64 hot.cpu.integer.mem (hot.cpu.integer.reg 2 + 304) = object)
    (convolution : KeepsWindow hot.cpu.integer beforeRet.cpu.integer)
    (pc : beforeRet.cpu.integer.pc = 0x8be18) (live : beforeRet.cpu.integer.exit = none)
    (link : aligned (beforeRet.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom ConvRestore.domain c.cpu.integer) beforeRet ret) :
    ret.cpu.integer.pc = 0x8be48 ∧ ret.cpu.integer.exit = none ∧
      ret.cpu.integer.reg 1 = 0x89f44 ∧ ret.cpu.integer.reg 8 = object ∧
      ret.cpu.integer.reg 2 = hot.cpu.integer.reg 2 + 320 ∧
      ret.cpu.integer.reg 11 = beforeRet.cpu.integer.reg 11 := by
  have popped := conv_restore_process image pc live link run
  have sameSp := convolution.1
  have ra : read64 beforeRet.cpu.integer.mem (hot.cpu.integer.reg 2 + 312) =
      read64 hot.cpu.integer.mem (hot.cpu.integer.reg 2 + 312) := by
    apply preserves_saved_word
    intro i hi
    have bytes := convolution.2 (8+i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at bytes
    simpa only [BitVec.add_assoc, show (304 : Word) + 8#64 = 312 by decide] using bytes
  have obj : read64 beforeRet.cpu.integer.mem (hot.cpu.integer.reg 2 + 304) =
      read64 hot.cpu.integer.mem (hot.cpu.integer.reg 2 + 304) :=
    preserves_saved_word (fun i hi => convolution.2 i (by omega))
  refine ⟨popped.pc, popped.live, ?_, ?_, ?_, popped.a1⟩
  · exact popped.link.trans ((congrArg (fun sp => read64 beforeRet.cpu.integer.mem (sp + 312)) sameSp).trans
      (ra.trans savedLink))
  · exact popped.object.trans ((congrArg (fun sp => read64 beforeRet.cpu.integer.mem (sp + 304)) sameSp).trans
      (obj.trans savedObject))
  · exact popped.sp.trans (congrArg (fun sp => sp + 320) sameSp)

#print axioms restored_hot_words

/-- Save a dispatcher's actual link, carry it across the verified caller
prefix and typed convolution, then recover the link for the paired return. -/
theorem restore_dispatch_link {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {caller conv saved hot beforeRet ret : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : caller.cpu.integer.pc = 0x89f34) (live : caller.cpu.integer.exit = none)
    (link : aligned (caller.cpu.integer.reg 1) 4)
    (registered : Registered caller.cpu.integer.mem (caller.cpu.integer.reg 26))
    (dispatch : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => DispatchPC c.cpu.integer) caller conv)
    (save : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom ConvSave.domain c.cpu.integer) conv saved)
    (callerFrame : KeepsWindow saved.cpu.integer hot.cpu.integer)
    (convolution : KeepsWindow hot.cpu.integer beforeRet.cpu.integer)
    (retPc : beforeRet.cpu.integer.pc = 0x8be18)
    (retLive : beforeRet.cpu.integer.exit = none)
    (retLink : aligned (beforeRet.cpu.integer.reg 1) 4)
    (restore : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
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

end Person.Program.Dispatch.Process
