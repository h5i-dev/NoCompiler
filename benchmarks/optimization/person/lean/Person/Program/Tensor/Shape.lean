import Person.Program.Tensor.DimsSelection
open NoCompiler.ISA.RV64.Rel

/-! # The conv node's input and output shapes

The node's output and input tensors through the live interpreter context (`node_eval_output_rank`,
the input wrappers), and the model's rank installed by the allocator (`install_model_rank`). -/

namespace Person.Program.Tensor.Shape
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Deployment.RV64.Elf
open NoCompiler.Deployment
open NoCompiler.Deployment.RV64 NoCompiler.ISA.RV64.Rel.MixedBlock
set_option maxRecDepth 12000
set_option maxHeartbeats 400000
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen

section NodeOutput
open Person.Program.Caller.Plans Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen

private def outputCode : Code :=
  ⟨0x909b4, #[0x0085b583#32, 0x20b645b3#32, 0x0045a583#32, 0xffff7317#32]⟩

private def outputDomain : Dom := [(0x909b4, 16)]
private def outputCuts : List (Word × Nat) := [(0x909c4, 1)]

private def outputTree : Gen.Replay :=
  .next 0x909b4 0x0085b583 (.next 0x909b8 0x20b645b3
    (.next 0x909bc 0x0045a583 (.next 0x909c0 0xffff7317 (.stop (some 0x909c4)))))

/-- GetEvalOutput obtains a tensor number from the node's output int array. -/
def nodeOutputIndex (s : State) : Word :=
  let base := loadVal .ld s.mem (s.reg 11 + 8)
  loadVal .lw s.mem (base + 4 * s.reg 12 + 4)

private def outputIndexTerm : Tm :=
  let base := Tm.ld .ld (.mvar 0) (.rop .add (.var 11) (.lit 8))
  .ld .lw (.mvar 0) (.rop .add (.rop .add (.rop .mul (.lit 4) (.var 12)) base) (.lit 4))

private theorem outputBinding {img : NoCompiler.ISA.RV64.Mixed.Image}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) : bindB img outputCode = true := by
  have left : bindB Person.Program.Original.imgL outputCode = true := by rw [bindB_eq, Person.Program.Original.fetchL]; decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Program.Original.imgL.fetch), left]
    intro k hk
    have checked : (List.range outputCode.words.size).all (fun k =>
      let p := outputCode.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have zones := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm

private structure OutputSetup (s t : State) : Prop where
  pc : t.pc = 0x909c4
  live : t.exit = none
  mem : t.mem = s.mem
  handle : t.reg 10 = s.reg 10
  index : t.reg 11 = nodeOutputIndex s
  link : t.reg 1 = s.reg 1
  sp : t.reg 2 = s.reg 2
  target : t.reg 6 = 0x879c0

private theorem output_setup {s t : State}
    (pc : s.pc = 0x909b4) (live : s.exit = none)
    (link : aligned (s.reg 1) 4)
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf outputCode) (inDom outputDomain) s t) :
    OutputSetup s t := by
  have checked : ((play outputCode outputDomain outputCuts 4 0x909b4 [] outputTree).getD []).all
      (fun o => o.1.pc == some 0x909c4 && o.1.mem == .mvar 0 && Gen.get o.1 10 == .var 10 &&
        Gen.get o.1 11 == outputIndexTerm && Gen.get o.1 1 == .var 1 && Gen.get o.1 2 == .var 2 &&
        Gen.get o.1 6 == .lit 0x879c0) = true := by decide +kernel
  have rep := Gen.entrySide_rep (M := mach outputCode) 1 s 0x909b4 pc live trivial
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨u, _, result, _, tail, _⟩ := applyPlan (fun _ _ h => h)
    (full := outputCode) (slice := outputCode) (D := outputDomain) (cuts := outputCuts)
    (entry := 0x909b4) (seed := []) (fuel := 4) (tree := outputTree)
    (by decide +kernel) rep link (by simp [Path.Holds]) n (Post := OutputSetup s)
    (fun o member _ v represented => by
      have facts := List.all_eq_true.mp checked _ member
      simp only [Bool.and_eq_true, beq_iff_eq] at facts
      obtain ⟨⟨⟨⟨⟨⟨atPc, mem⟩, handle⟩, index⟩, ra⟩, sp⟩, target⟩ := facts
      have m := represented.2.2.2.2.1
      have r10 := represented.2.2.1 10 (by decide)
      have r11 := represented.2.2.1 11 (by decide)
      have r1 := represented.2.2.1 1 (by decide)
      have r2 := represented.2.2.1 2 (by decide)
      have r6 := represented.2.2.1 6 (by decide)
      rw [mem] at m
      rw [handle] at r10
      rw [index] at r11
      rw [ra] at r1
      rw [sp] at r2
      rw [target] at r6
      refine ⟨pc_of_output represented atPc, represented.2.1, m, r10, ?_, r1, r2, r6⟩
      let base := loadVal .ld s.mem (s.reg 11 + 8)
      change v.reg 11 = loadVal .lw s.mem (4 * s.reg 12 + base + 4) at r11
      rw [BitVec.add_comm (4 * s.reg 12) base] at r11
      exact r11)
  have outside : ¬ inDom outputDomain u := fun h => (by decide : ¬ outputDomain.mem 0x909c4) (result.pc ▸ h.1)
  have final := tail.final outside
  subst t
  exact result

private def OutputWrapperPC (s : State) : Prop := inDom outputDomain s ∨ s.pc = 0x909c4

private theorem output_wrapper_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909b4) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => OutputWrapperPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x88080 ∧ t.cpu.integer.exit = none ∧ t.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ t.cpu.integer.reg 10 = s.cpu.integer.reg 10 ∧
      t.cpu.integer.reg 11 = nodeOutputIndex s.cpu.integer ∧ t.cpu.integer.mem = s.cpu.integer.mem := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨a, _, prep, tail, _, _⟩ := n.split
    (inner := fun c : NoCompiler.Deployment.Linux.Config OS => inDom outputDomain c.cpu.integer) (fun _ h => Or.inl h)
  have plain := contiguous_aligned_process_run (n := 4)
    (outputBinding image) (by decide) (by decide +kernel) prep (by rw [pc]; decide)
  have ready := output_setup pc live link plain
  cases tail with
  | done stop => exact (stop (Or.inr ready.pc)).elim
  | @step _ _ b _ _ next tail =>
    have invoke := ordinary_process_effect image ready.pc (raw := 0x6c030067)
      (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
      (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x6c030067) =
        some (.integer (.jalr 0 6 1728)) by decide) (by decide)
      (endState := a.cpu.integer.setPc 0x88080)
      (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, ready.pc, ready.target, NoCompiler.ISA.RV64.Lowering.setReg_zero]; rfl) next
    have nextPc : b.cpu.integer.pc = 0x88080 := congrArg State.pc invoke
    have outside : ¬ OutputWrapperPC b.cpu.integer := by
      rintro (h | h)
      · exact (by decide : ¬ outputDomain.mem 0x88080) (nextPc ▸ h.1)
      · exact (by decide : (0x88080 : Word) ≠ 0x909c4) (nextPc.symm.trans h)
    have done := tail.final outside
    subst t
    exact ⟨nextPc, by rw [invoke, State.setPc_exit, ready.live],
      by rw [invoke, State.setPc_reg, ready.link], by rw [invoke, State.setPc_reg, ready.sp],
      by rw [invoke, State.setPc_reg, ready.handle], by rw [invoke, State.setPc_reg, ready.index],
      by rw [invoke, State.setPc_mem, ready.mem]⟩

#print axioms output_wrapper_process

def EvalOutputPC (s : State) : Prop := OutputWrapperPC s ∨ EvalContextCallPC s

private theorem node_rank_of_wrapper {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {obj selected transferPC : Word} {count : Nat} {wrapperDomain : Dom}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ ((inDom wrapperDomain (s.cpu.integer.setPc (s.cpu.integer.reg 1)) ∨
      s.cpu.integer.reg 1 = transferPC) ∨ EvalContextCallPC (s.cpu.integer.setPc (s.cpu.integer.reg 1))))
    (context : MicroContextLinked s.cpu.integer (s.cpu.integer.reg 10) obj)
    (slotBytes : ∀ j < 8, s.cpu.integer.mem (0x60dc0 + BitVec.ofNat 64 j) =
       (Person.Program.Original.elfL.byte (0x60dc0 + BitVec.ofNat 64 j)).getD 0)
    (index : selected.toNat < count)
    (ranks : ∀ i < count, EvalTensorRank s.cpu.integer.mem
      (24 * BitVec.ofNat 64 i + lookupTensorBase (s.cpu.integer.setReg 10 obj)))
    (wrapper : ∀ a, Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom wrapperDomain c.cpu.integer ∨ c.cpu.integer.pc = transferPC) s a →
      a.cpu.integer.pc = 0x88080 ∧ a.cpu.integer.exit = none ∧ a.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧
      a.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ a.cpu.integer.reg 10 = s.cpu.integer.reg 10 ∧
      a.cpu.integer.reg 11 = selected ∧ a.cpu.integer.mem = s.cpu.integer.mem)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => (inDom wrapperDomain c.cpu.integer ∨ c.cpu.integer.pc = transferPC) ∨
        EvalContextCallPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 10) ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨a, _, call, suffix, _, _⟩ := n.split
    (inner := fun c : NoCompiler.Deployment.Linux.Config OS => (inDom wrapperDomain c.cpu.integer ∨ c.cpu.integer.pc = transferPC)) (fun _ h => Or.inl h)
  obtain ⟨aPc, aLive, aLink, aSP, aCtx, aIndex, aMem⟩ := wrapper _ call
  obtain ⟨b, _, helper, rest, _, _⟩ := suffix.split
    (inner := fun c : NoCompiler.Deployment.Linux.Config OS => EvalContextCallPC c.cpu.integer) (fun _ h => Or.inr h)
  have aReady : MicroContextLinked a.cpu.integer (a.cpu.integer.reg 10) obj := by
    unfold MicroContextLinked MicroContextVptr at context ⊢
    rwa [aMem, aCtx]
  have method (j : Nat) (hi : j < 8) : a.cpu.integer.mem (0x60dc0 + BitVec.ofNat 64 j) =
      (Person.Program.Original.elfL.byte (0x60dc0 + BitVec.ofNat 64 j)).getD 0 :=
    (congrFun aMem _).trans (slotBytes j hi)
  have table :
      lookupTensorBase (a.cpu.integer.setReg 10 obj) = lookupTensorBase (s.cpu.integer.setReg 10 obj) := by
    unfold lookupTensorBase lookupContext
    simp only [State.setReg_mem, State.reg_setReg_same _ 10 _ (by decide), aMem]
  have samePC : (a.cpu.integer.setPc (a.cpu.integer.reg 1)).pc =
      (s.cpu.integer.setPc (s.cpu.integer.reg 1)).pc := aLink
  have outsideInner : ¬ EvalContextCallPC (a.cpu.integer.setPc (a.cpu.integer.reg 1)) := by
    intro h
    apply outsideLink
    apply Or.inr
    rcases h with h | h | h
    · exact Or.inl ⟨samePC ▸ h.1, live⟩
    · exact Or.inr (Or.inl (samePC.symm.trans h))
    · unfold EvalLookupPC at h
      rw [samePC] at h
      exact Or.inr (Or.inr h)
  obtain ⟨bPc, rank, bMem, bSP⟩ := context_eval_tensor_rank image aPc aLive (by rwa [aLink])
    outsideInner aReady method (by rwa [aIndex]) (fun i hi => aMem.symm ▸ (table.symm ▸ ranks i hi)) helper
  have bPc' := bPc.trans aLink
  have outside : ¬ ((inDom wrapperDomain b.cpu.integer ∨ b.cpu.integer.pc = transferPC) ∨
      EvalContextCallPC b.cpu.integer) := by
    intro h
    apply outsideLink
    rcases h with (h | h) | (h | h | h)
    · exact Or.inl (Or.inl ⟨bPc' ▸ h.1, live⟩)
    · exact Or.inl (Or.inr (bPc'.symm.trans h))
    · exact Or.inr (Or.inl ⟨bPc' ▸ h.1, live⟩)
    · exact Or.inr (Or.inr (Or.inl (bPc'.symm.trans h)))
    · unfold EvalLookupPC at h
      rw [bPc'] at h
      exact Or.inr (Or.inr (Or.inr h))
  have finish := rest.final outside
  subst t
  exact ⟨bPc', rank, bMem.trans aMem, bSP.trans aSP⟩


/-- The linked GetEvalOutput path loads the output's tensor index, resolves
the virtual context method, and returns the corresponding live rank. -/
theorem node_eval_output_rank {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {obj : Word} {count : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909b4) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ EvalOutputPC (s.cpu.integer.setPc (s.cpu.integer.reg 1)))
    (context : MicroContextLinked s.cpu.integer (s.cpu.integer.reg 10) obj)
    (slotBytes : ∀ j < 8, s.cpu.integer.mem (0x60dc0 + BitVec.ofNat 64 j) =
       (Person.Program.Original.elfL.byte (0x60dc0 + BitVec.ofNat 64 j)).getD 0)
    (index : (nodeOutputIndex s.cpu.integer).toNat < count)
    (ranks : ∀ i < count, EvalTensorRank s.cpu.integer.mem
      (24 * BitVec.ofNat 64 i + lookupTensorBase (s.cpu.integer.setReg 10 obj)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => EvalOutputPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 10) ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 :=
  node_rank_of_wrapper image live link outsideLink context slotBytes index ranks
    (fun _ path => output_wrapper_process image pc live link path) run

#print axioms node_eval_output_rank

end NodeOutput

section NodeInput
open Person.Program.Caller.Plans Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen

private def inputCode : Code := ⟨0x9097c, #[0x0005b583#32, 0x0005a683#32, 0x00062713#32,
  0x00d626b3#32, 0x0016c693#32, 0x00d766b3#32, 0x00069c63#32, 0x20b645b3#32,
  0x0045a583#32, 0x0005c663#32, 0xffff7317#32, 0x6dc30067#32, 0x00000513#32]⟩

private def inputDomain : Dom := [(0x9097c, 44), (0x909ac, 4)]
private def inputCuts : List (Word × Nat) := [(0x909a8, 1), (0x909b0, 1)]
private def badInput : Gen.Replay := .next 0x909ac 0x00000513 (.stop (some 0x909b0))

private def inputTree : Gen.Replay :=
  .next 0x9097c 0x0005b583 (.next 0x90980 0x0005a683 (.next 0x90984 0x00062713
    (.next 0x90988 0x00d626b3 (.next 0x9098c 0x0016c693 (.next 0x90990 0x00d766b3
      (.fork 0x90994 0x00069c63 badInput (.next 0x90998 0x20b645b3
        (.next 0x9099c 0x0045a583 (.fork 0x909a0 0x0005c663 badInput
          (.next 0x909a4 0xffff7317 (.stop (some 0x909a8))))))))))))

private def inputPaths := (play inputCode inputDomain inputCuts 13 0x9097c [] inputTree).getD []

def nodeInputSize (s : State) : Word := loadVal .lw s.mem (loadVal .ld s.mem (s.reg 11))

def nodeInputIndex (s : State) : Word :=
  let base := loadVal .ld s.mem (s.reg 11)
  loadVal .lw s.mem (base + 4 * s.reg 12 + 4)

private def inputArray : Tm := .ld .ld (.mvar 0) (.var 11)
private def inputSizeTerm : Tm := .ld .lw (.mvar 0) inputArray
private def inputIndexTerm : Tm :=
  .ld .lw (.mvar 0) (.rop .add (.rop .add (.rop .mul (.lit 4) (.var 12)) inputArray) (.lit 4))

private def validInputTest : Tm :=
  .br .beq
    (.rop .or (.b2w (.br .blt (.var 12) (.lit 0)))
      (.b2w (.bnot (.br .blt (.var 12) inputSizeTerm)))) (.lit 0)

private def negativeTensor : Tm := .br .blt inputIndexTerm (.lit 0)

private theorem inputPathsChecked :
    inputPaths.all (fun o => o.1.mem == .mvar 0 && Gen.get o.1 1 == .var 1 && Gen.get o.1 2 == .var 2 &&
      ((o.1.pc == some 0x909a8 && Gen.get o.1 11 == inputIndexTerm && Gen.get o.1 6 == .lit 0x879a4 &&
        Gen.get o.1 10 == .var 10) ||
        (o.1.pc == some 0x909b0 && (o.2.contains (validInputTest, false) ||
          o.2.contains (negativeTensor, true))))) = true := by
  decide +kernel

private structure InputSetup (s t : State) : Prop where
  pc : t.pc = 0x909a8
  live : t.exit = none
  mem : t.mem = s.mem
  handle : t.reg 10 = s.reg 10
  index : t.reg 11 = nodeInputIndex s
  link : t.reg 1 = s.reg 1
  sp : t.reg 2 = s.reg 2
  target : t.reg 6 = 0x879a4

private theorem input_index_at_env (s : State) :
    inputIndexTerm.W (Gen.entryEnv (M := mach inputCode) s) = nodeInputIndex s := by
  let base := loadVal .ld s.mem (s.reg 11)
  change loadVal .lw s.mem (4 * s.reg 12 + base + 4) =
    loadVal .lw s.mem (base + 4 * s.reg 12 + 4)
  rw [BitVec.add_comm (4 * s.reg 12) base]

private theorem input_setup {s t : State}
    (pc : s.pc = 0x9097c) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (nonnegative : 0 ≤ (s.reg 12).toInt)
    (within : (s.reg 12).toInt < (nodeInputSize s).toInt)
    (present : 0 ≤ (nodeInputIndex s).toInt)
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf inputCode) (inDom inputDomain) s t) :
    InputSetup s t := by
  let rho := Gen.entryEnv (M := mach inputCode) s
  have a : (s.reg 12).slt 0 = false := by
    have n : ¬ (s.reg 12).toInt < (0 : Word).toInt := by
      change ¬ (s.reg 12).toInt < 0
      omega
    exact Bool.eq_false_iff.mpr (fun h => n (BitVec.slt_iff_toInt_lt.mp h))
  have b : (s.reg 12).slt (nodeInputSize s) = true := BitVec.slt_iff_toInt_lt.mpr within
  have valid : validInputTest.B rho = true := by
    change ((bool64 ((s.reg 12).slt 0) ||| bool64 (!(s.reg 12).slt (nodeInputSize s))) == (0 : Word)) = true
    rw [a, b]
    rfl
  have c : (nodeInputIndex s).slt 0 = false := by
    have n : ¬ (nodeInputIndex s).toInt < (0 : Word).toInt := by
      change ¬ (nodeInputIndex s).toInt < 0
      omega
    exact Bool.eq_false_iff.mpr (fun h => n (BitVec.slt_iff_toInt_lt.mp h))
  have good : negativeTensor.B rho = false := by
    change (inputIndexTerm.W rho).slt 0 = false
    rw [input_index_at_env]
    exact c
  have rep := Gen.entrySide_rep (M := mach inputCode) 1 s 0x9097c pc live trivial
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨u, _, result, _, tail, _⟩ := applyPlan (fun _ _ h => h)
    (full := inputCode) (slice := inputCode) (D := inputDomain) (cuts := inputCuts)
    (entry := 0x9097c) (seed := []) (fuel := 13) (tree := inputTree)
    (by decide +kernel) rep link (by simp [Path.Holds]) n (Post := InputSetup s)
    (fun o member path v represented => by
      have facts := List.all_eq_true.mp inputPathsChecked o member
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at facts
      obtain ⟨⟨⟨mem, ra⟩, sp⟩, fields⟩ := facts
      have m := represented.2.2.2.2.1
      have r10 := represented.2.2.1 10 (by decide)
      have r1 := represented.2.2.1 1 (by decide)
      have r2 := represented.2.2.1 2 (by decide)
      rw [mem] at m
      rw [ra] at r1
      rw [sp] at r2
      rcases fields with ⟨⟨⟨next, index⟩, address⟩, handle⟩ | ⟨_, rejected⟩
      · have r11 := represented.2.2.1 11 (by decide)
        have r6 := represented.2.2.1 6 (by decide)
        rw [handle] at r10
        rw [index] at r11
        rw [address] at r6
        exact ⟨pc_of_output represented next, represented.2.1, m, r10,
          r11.trans (input_index_at_env s), r1, r2, r6⟩
      · rcases rejected with indices | missing
        · exact ((by decide : true ≠ false) (valid.symm.trans (path _ (List.contains_iff_mem.mp indices)))).elim
        · exact ((by decide : false ≠ true) (good.symm.trans (path _ (List.contains_iff_mem.mp missing)))).elim)
  have outside : ¬ inDom inputDomain u :=
    fun h => (by decide : ¬ inputDomain.mem 0x909a8) (result.pc ▸ h.1)
  have final := tail.final outside
  subst t
  exact result

private theorem inputBinding {img : NoCompiler.ISA.RV64.Mixed.Image}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) : bindB img inputCode = true := by
  have left : bindB Person.Program.Original.imgL inputCode = true := by rw [bindB_eq, Person.Program.Original.fetchL]; decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Program.Original.imgL.fetch), left]
    intro k hk
    have checked : (List.range inputCode.words.size).all (fun k =>
      let p := inputCode.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have zones := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm

private def indexes : List Nat := List.range 11 ++ [12]

private theorem inputCoverage (u : State) (active : inDom inputDomain u) (alignedPc : aligned u.pc 4) :
    ∃ i successors, inputCode.instr u.pc = some i ∧
      staticSuccs u.pc .ordinary (.integer i) = some successors ∧ ∀ p ∈ successors, aligned p 4 := by
  let d := (u.pc - inputCode.base).toNat
  have regions : d < 44 ∨ (u.pc - 0x909ac).toNat < 4 := by
    simpa [Machine.Dom.mem, Machine.Region.mem, inputDomain, inputCode, d] using active.1
  have range : d < 44 ∨ (48 ≤ d ∧ d < 52) := by
    rcases regions with h | h
    · exact Or.inl h
    · right
      have eq : u.pc - inputCode.base = (u.pc - 0x909ac) + 48 := by
        calc
          _ = (u.pc - inputCode.base - (48 : Word)) + 48 := (BitVec.sub_add_cancel _ _).symm
          _ = _ := by rw [BitVec.sub_sub]; rfl
      unfold d
      rw [eq, BitVec.toNat_add]
      change 48 ≤ ((u.pc - 0x909ac).toNat + 48) % 2^64 ∧
        ((u.pc - 0x909ac).toNat + 48) % 2^64 < 52
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have multiple : d % 4 = 0 := by
    change u.pc.toNat % 4 = 0 at alignedPc
    unfold d inputCode
    bv_omega
  have k : d / 4 ∈ indexes := by
    simp only [indexes, List.mem_append, List.mem_range, List.mem_singleton]
    omega
  have pc : u.pc = inputCode.base + BitVec.ofNat 64 (4*(d/4)) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero multiple)]
    unfold d
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have checked : indexes.all (alignedCodeRow inputCode) = true := by decide +kernel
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

private def InputWrapperPC (s : State) : Prop := inDom inputDomain s ∨ s.pc = 0x909a8

private theorem input_wrapper_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x9097c) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (nonnegative : 0 ≤ (s.cpu.integer.reg 12).toInt)
    (within : (s.cpu.integer.reg 12).toInt < (nodeInputSize s.cpu.integer).toInt)
    (present : 0 ≤ (nodeInputIndex s.cpu.integer).toInt)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => InputWrapperPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x88080 ∧ t.cpu.integer.exit = none ∧ t.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ t.cpu.integer.reg 10 = s.cpu.integer.reg 10 ∧
      t.cpu.integer.reg 11 = nodeInputIndex s.cpu.integer ∧ t.cpu.integer.mem = s.cpu.integer.mem := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨a, _, prep, tail, _, _⟩ := n.split
    (inner := fun c : NoCompiler.Deployment.Linux.Config OS => inDom inputDomain c.cpu.integer) (fun _ h => Or.inl h)
  have plain := bound_aligned_process_run (inputBinding image) inputCoverage prep (by rw [pc]; decide)
  have ready := input_setup pc live link nonnegative within present plain
  cases tail with
  | done stop => exact (stop (Or.inr ready.pc)).elim
  | @step _ _ b _ _ next tail =>
    have invoke := ordinary_process_effect image ready.pc (raw := 0x6dc30067)
      (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
      (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x6dc30067) =
        some (.integer (.jalr 0 6 1756)) by decide) (by decide)
      (endState := a.cpu.integer.setPc 0x88080)
      (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, ready.pc, ready.target, NoCompiler.ISA.RV64.Lowering.setReg_zero]; rfl) next
    have nextPc : b.cpu.integer.pc = 0x88080 := congrArg State.pc invoke
    have outside : ¬ InputWrapperPC b.cpu.integer := by
      rintro (h | h)
      · exact (by decide : ¬ inputDomain.mem 0x88080) (nextPc ▸ h.1)
      · exact (by decide : (0x88080 : Word) ≠ 0x909a8) (nextPc.symm.trans h)
    have done := tail.final outside
    subst t
    exact ⟨nextPc, by rw [invoke, State.setPc_exit, ready.live],
      by rw [invoke, State.setPc_reg, ready.link], by rw [invoke, State.setPc_reg, ready.sp],
      by rw [invoke, State.setPc_reg, ready.handle], by rw [invoke, State.setPc_reg, ready.index],
      by rw [invoke, State.setPc_mem, ready.mem]⟩

#print axioms input_wrapper_process

def EvalInputPC (s : State) : Prop := InputWrapperPC s ∨ EvalContextCallPC s

/-- The linked GetEvalInput path loads the input's tensor index, resolves
the virtual context method, and returns the corresponding live rank. -/
theorem node_eval_input_rank {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {obj : Word} {count : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x9097c) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ EvalInputPC (s.cpu.integer.setPc (s.cpu.integer.reg 1)))
    (context : MicroContextLinked s.cpu.integer (s.cpu.integer.reg 10) obj)
    (slotBytes : ∀ j < 8, s.cpu.integer.mem (0x60dc0 + BitVec.ofNat 64 j) =
       (Person.Program.Original.elfL.byte (0x60dc0 + BitVec.ofNat 64 j)).getD 0)
    (nonnegative : 0 ≤ (s.cpu.integer.reg 12).toInt)
    (within : (s.cpu.integer.reg 12).toInt < (nodeInputSize s.cpu.integer).toInt)
    (present : 0 ≤ (nodeInputIndex s.cpu.integer).toInt)
    (index : (nodeInputIndex s.cpu.integer).toNat < count)
    (ranks : ∀ i < count, EvalTensorRank s.cpu.integer.mem
      (24 * BitVec.ofNat 64 i + lookupTensorBase (s.cpu.integer.setReg 10 obj)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => EvalInputPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 10) ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 :=
  node_rank_of_wrapper image live link outsideLink context slotBytes index ranks
    (fun _ path => input_wrapper_process image pc live link nonnegative within present path) run

#print axioms node_eval_input_rank

end NodeInput

theorem EvalTensorRank.transport {initial final : Mem} {tensor : Word}
    (rank : EvalTensorRank initial tensor)
    (pointer : ∀ i < 8, final (tensor + 8 + BitVec.ofNat 64 i) =
      initial (tensor + 8 + BitVec.ofNat 64 i))
    (header : ∀ i < 4, let dims := loadVal .ld initial (tensor + 8)
      final (dims + BitVec.ofNat 64 i) = initial (dims + BitVec.ofNat 64 i)) :
    EvalTensorRank final tensor := by
  have retained : loadVal .ld final (tensor + 8) = loadVal .ld initial (tensor + 8) :=
    loadVal_congr .ld (readLE_congr pointer)
  have count : loadVal .lw final (loadVal .ld initial (tensor + 8)) =
      loadVal .lw initial (loadVal .ld initial (tensor + 8)) :=
    loadVal_congr .lw (readLE_congr header)
  unfold EvalTensorRank at rank ⊢
  rwa [retained, count]

theorem rank_of_model {memory image : Mem} {tensor : Word} {k : Nat}
    (boundImage : image = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
      image = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (index : k < 89)
    (pointer : loadVal .ld memory (tensor + 8) = shapeAt image (tensorAt image k))
    (header : ∀ i < 4, let dims := shapeAt image (tensorAt image k)
      memory (dims + BitVec.ofNat 64 i) = image (dims + BitVec.ofNat 64 i)) :
    EvalTensorRank memory tensor := by
  have count : loadVal .lw memory (shapeAt image (tensorAt image k)) =
      loadVal .lw image (shapeAt image (tensorAt image k)) :=
    loadVal_congr .lw (readLE_congr header)
  unfold EvalTensorRank
  rw [pointer, count]
  exact (ranked boundImage index).2.2

/-- Installing the selected dimensions on an actual eval record establishes
the same live rank invariant used by ConvEval and writable tensor copies. -/
theorem install_model_rank {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {elfMem : Mem} {k : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (boundImage : elfMem = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
      elfMem = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (pc : s.cpu.integer.pc = 0x875e0) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (empty : s.cpu.integer.reg 9 = 0x60b60) (threshold : s.cpu.integer.reg 24 = 5)
    (index : k < 89) (descriptor : s.cpu.integer.reg 26 = tensorAt elfMem k)
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c → s.cpu.integer.mem a = elfMem a)
    (separate : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c →
      8 ≤ (a - (s.cpu.integer.reg 21 - 8)).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => InstallDimsPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x87490 ∧
      EvalTensorRank t.cpu.integer.mem (s.cpu.integer.reg 21 - 16) := by
  obtain ⟨exit, pointer, frame⟩ :=
    install_model_dims image boundImage pc live link empty threshold index descriptor readonly run
  have dimsField : s.cpu.integer.reg 21 - 16 + 8 = s.cpu.integer.reg 21 - 8 := by bv_omega
  refine ⟨exit, rank_of_model (memory := t.cpu.integer.mem) (tensor := s.cpu.integer.reg 21 - 16)
    boundImage index ?_ ?_⟩
  · exact (congrArg (loadVal .ld t.cpu.integer.mem) dimsField).trans pointer
  · intro i hi
    let dims := shapeAt elfMem (tensorAt elfMem k)
    obtain ⟨low, high, _⟩ := ranked boundImage index
    change 0x10000 ≤ dims.toNat at low
    change dims.toNat + 4 ≤ 0x8241c at high
    have small : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have sum : (dims + BitVec.ofNat 64 i).toNat = dims.toNat + i := by
      rw [BitVec.toNat_add, small, Nat.mod_eq_of_lt (by omega)]
    let x := dims + BitVec.ofNat 64 i
    have lo : 0x10000 ≤ x.toNat := by dsimp only [x]; rw [sum]; omega
    have hi' : x.toNat < 0x8241c := by dsimp only [x]; rw [sum]; omega
    exact (frame x (separate x lo hi')).trans (readonly x lo hi')

#print axioms install_model_rank

open Person.Fast.PersonFullUse in
/-- A linked allocator iteration publishes the live eval rank. The input
index comes from the allocator loop, and the descriptor value itself is
derived from the runtime selection and carried through conversion. -/
theorem allocator_iteration_rank {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s selected beforeInstall t : NoCompiler.Deployment.Linux.Config OS} {elfMem : Mem} {k : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (boundImage : elfMem = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
      elfMem = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (index : k < 89)
    (pc : s.cpu.integer.pc = 0x874fc) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (vector : s.cpu.integer.reg 10 = tensors s.cpu.integer.mem)
    (offset : s.cpu.integer.reg 25 &&& s.cpu.integer.reg 23 = BitVec.ofNat 64 (4*k))
    (selection : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom descriptorDomain c.cpu.integer) s selected)
    (conversion : Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => AllocatorTypePC c.cpu.integer) selected beforeInstall)
    (installPc : beforeInstall.cpu.integer.pc = 0x875e0)
    (installLive : beforeInstall.cpu.integer.exit = none)
    (installLink : aligned (beforeInstall.cpu.integer.reg 1) 4)
    (empty : beforeInstall.cpu.integer.reg 9 = 0x60b60)
    (threshold : beforeInstall.cpu.integer.reg 24 = 5)
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c →
      s.cpu.integer.mem a = elfMem a ∧ beforeInstall.cpu.integer.mem a = elfMem a)
    (separate : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c →
      8 ≤ (a - (beforeInstall.cpu.integer.reg 21 - 8)).toNat)
    (install : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => InstallDimsPC c.cpu.integer) beforeInstall t) :
    t.cpu.integer.pc = 0x87490 ∧
      EvalTensorRank t.cpu.integer.mem (selected.cpu.integer.reg 21 - 16) := by
  obtain ⟨_, _, chosen, _⟩ := select_tensor_descriptor image pc live link vector offset selection
  obtain ⟨_, actual⟩ := tensor_at_live boundImage index (fun a lo hi => (readonly a lo hi).1)
  obtain ⟨slot, carried⟩ := descriptor_survives_conversion image conversion
  have output := install_model_rank image boundImage installPc installLive installLink empty threshold index
    (carried.trans (chosen.trans actual)) (fun a lo hi => (readonly a lo hi).2) separate install
  rw [slot] at output
  exact output

#print axioms allocator_iteration_rank


#print axioms length_of_model_shape

#print axioms ranked

end Person.Program.Tensor.Shape
