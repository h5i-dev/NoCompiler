import Person.Program.Tensor.Model
open NoCompiler.ISA.RV64.Rel

/-! # The allocator's dimension selection

The descriptor selection, the linked allocator's dimension-selection block (FlatBuffers dims to
the stored dims pointer, `SelectDims`), the identity type conversion and the store, and the shape
call from the model (`shape_call_from_model`); live `GetEvalTensor` lookups keep the rank. -/

namespace Person.Program.Tensor.Shape
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Deployment.RV64.Elf
open NoCompiler.Deployment
open NoCompiler.Deployment.RV64 NoCompiler.ISA.RV64.Rel.MixedBlock
set_option maxRecDepth 12000
set_option maxHeartbeats 400000

section DescriptorSelection
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen

private def descriptorCode : Code :=
  ⟨0x874fc, #[0x017cf5b3#32, 0x00b50533#32, 0x00456583#32, 0x00450513#32, 0x00b50d33#32]⟩

def descriptorDomain : Dom := [(0x874fc, 20)]

private def descriptorCuts : List (Word × Nat) := [(0x87510, 1)]

private def descriptorTree : Gen.Replay :=
  .next 0x874fc 0x017cf5b3 (.next 0x87500 0x00b50533 (.next 0x87504 0x00456583
    (.next 0x87508 0x00450513 (.next 0x8750c 0x00b50d33 (.stop (some 0x87510))))))

private def descriptorBase : Tm := .rop .add (.var 10) (.rop .and (.var 23) (.var 25))

private def descriptorResult : Tm :=
  .rop .add (.rop .add descriptorBase
    (.ld .lwu (.mvar 0) (.rop .add descriptorBase (.lit 4)))) (.lit 4)

private theorem descriptorBinding {img : NoCompiler.ISA.RV64.Mixed.Image}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) :
    bindB img descriptorCode = true := by
  have left : bindB Person.Program.Original.imgL descriptorCode = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Program.Original.imgL.fetch), left]
    intro k hk
    have unchanged : (List.range descriptorCode.words.size).all (fun k =>
      let p := descriptorCode.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ safe.1 safe.2).symm

/-- The linked allocator computes the tensor descriptor from the actual
vector and bounded byte offset. The only data access is the vector entry. -/
theorem select_tensor_descriptor {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {k : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x874fc) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (vector : s.cpu.integer.reg 10 = tensors s.cpu.integer.mem)
    (index : s.cpu.integer.reg 25 &&& s.cpu.integer.reg 23 = BitVec.ofNat 64 (4*k))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom descriptorDomain c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x87510 ∧ t.cpu.integer.exit = none ∧
      t.cpu.integer.reg 26 = tensorAt s.cpu.integer.mem k ∧
      t.cpu.integer.mem = s.cpu.integer.mem := by
  have plain := Person.Program.Caller.Provenance.contiguous_aligned_process_run (n := 5)
    (descriptorBinding image) (by decide) (by decide +kernel) run (by rw [pc]; decide)
  have rep := Gen.entrySide_rep (M := mach descriptorCode) 1 s.cpu.integer 0x874fc pc live trivial
  obtain ⟨_, counted⟩ := Core.Run.toN plain
  let outs := (play descriptorCode descriptorDomain descriptorCuts 5 0x874fc [] descriptorTree).getD []
  have outputs : outs.all (fun o => o.1.pc == some 0x87510 &&
      Gen.get o.1 26 == descriptorResult && o.1.mem == .mvar 0) = true := by decide +kernel
  obtain ⟨u, _, result, _, tail, _⟩ := applyPlan (fun _ _ h => h)
    (full := descriptorCode) (slice := descriptorCode) (D := descriptorDomain)
    (cuts := descriptorCuts) (entry := 0x874fc) (seed := [])
    (fuel := 5) (tree := descriptorTree) (by decide +kernel) rep link
    (by simp [Path.Holds]) counted
    (Post := fun v => v.pc = 0x87510 ∧ v.exit = none ∧
      v.reg 26 = tensorAt s.cpu.integer.mem k ∧ v.mem = s.cpu.integer.mem)
    (fun o member _ v represented => by
      have cert := List.all_eq_true.mp outputs o member
      simp only [Bool.and_eq_true, beq_iff_eq] at cert
      have reg := represented.2.2.1 26 (by decide)
      rw [cert.1.2] at reg
      let base := s.cpu.integer.reg 10 + (s.cpu.integer.reg 23 &&& s.cpu.integer.reg 25)
      change v.reg 26 = base + loadVal .lwu s.cpu.integer.mem (base + 4) + 4 at reg
      have reorder : base + loadVal .lwu s.cpu.integer.mem (base + 4) + 4 =
          offset32 s.cpu.integer.mem (base + 4) := by
        unfold offset32
        bv_omega
      rw [reorder] at reg
      unfold base at reg
      rw [BitVec.and_comm (s.cpu.integer.reg 23) (s.cpu.integer.reg 25)] at reg
      have mem := represented.2.2.2.2.1
      rw [cert.2] at mem
      have a : tensors s.cpu.integer.mem + BitVec.ofNat 64 (4*k) + 4 =
          tensors s.cpu.integer.mem + 4 + BitVec.ofNat 64 (4*k) := by bv_omega
      rw [vector, index, a] at reg
      exact ⟨pc_of_output represented cert.1.1, represented.2.1, reg, mem⟩)
  have outside : ¬ inDom descriptorDomain u :=
    fun h => (by decide : ¬ descriptorDomain.mem 0x87510) (result.1 ▸ h.1)
  have final := tail.final outside
  rw [final]
  exact result

#print axioms select_tensor_descriptor

end DescriptorSelection

private def conversionRows : List Row := [
  ⟨0x87510, (.ordinary, 0x000ab023)⟩, ⟨0x87514, (.ordinary, 0xfe0abc23)⟩,
  ⟨0x87518, (.ordinary, 0xfe0ab823)⟩, ⟨0x8751c, (.ordinary, 0x000d2503)⟩,
  ⟨0x87520, (.ordinary, 0x40ad05b3)⟩, ⟨0x87524, (.ordinary, 0x0005d603)⟩,
  ⟨0x87528, (.ordinary, 0x00000513)⟩, ⟨0x8752c, (.ordinary, 0x00700693)⟩,
  ⟨0x87530, (.ordinary, 0x00d66a63)⟩, ⟨0x87534, (.ordinary, 0x0065d503)⟩,
  ⟨0x87538, (.ordinary, 0x00050663)⟩, ⟨0x8753c, (.ordinary, 0x00ad0533)⟩,
  ⟨0x87540, (.ordinary, 0x00054503)⟩, ⟨0x87544, (.ordinary, 0x60451513)⟩,
  ⟨0x87548, (.ordinary, 0x000a8593)⟩, ⟨0x8754c, (.ordinary, 0xffffe097)⟩,
  ⟨0x87550, (.ordinary, 0x974080e7)⟩, ⟨0x87554, (.ordinary, 0x0c051263)⟩,
  ⟨0x87558, (.ordinary, 0x000d2503)⟩, ⟨0x8755c, (.ordinary, 0x40ad0533)⟩,
  ⟨0x87560, (.ordinary, 0x00055583)⟩, ⟨0x87564, (.ordinary, 0x00900613)⟩,
  ⟨0x87568, (.ordinary, 0x02c5e063)⟩, ⟨0x8756c, (.ordinary, 0x00855503)⟩,
  ⟨0x87570, (.ordinary, 0x00050e63)⟩, ⟨0x87574, (.ordinary, 0x00ad0533)⟩,
  ⟨0x87578, (.ordinary, 0x00052503)⟩, ⟨0x8757c, (.ordinary, 0x02251513)⟩,
  ⟨0x87580, (.ordinary, 0x02055513)⟩, ⟨0x87584, (.ordinary, 0x0080006f)⟩,
  ⟨0x87588, (.ordinary, 0x00000513)⟩, ⟨0x8758c, (.ordinary, 0x00a98533)⟩,
  ⟨0x87590, (.ordinary, 0x00456583)⟩, ⟨0x87594, (.ordinary, 0x00450513)⟩,
  ⟨0x87598, (.ordinary, 0x00b50533)⟩, ⟨0x8759c, (.ordinary, 0x00052583)⟩,
  ⟨0x875a0, (.ordinary, 0x40b505b3)⟩, ⟨0x875a4, (.ordinary, 0x0005d603)⟩,
  ⟨0x875a8, (.ordinary, 0x03866663)⟩, ⟨0x875ac, (.ordinary, 0x0045d583)⟩,
  ⟨0x875b0, (.ordinary, 0x02058263)⟩, ⟨0x875b4, (.ordinary, 0x00b50533)⟩,
  ⟨0x875b8, (.ordinary, 0x00056583)⟩, ⟨0x875bc, (.ordinary, 0x00b505b3)⟩,
  ⟨0x875c0, (.ordinary, 0x0005a603)⟩, ⟨0x875c4, (.ordinary, 0x00000513)⟩,
  ⟨0x875c8, (.ordinary, 0x00060863)⟩, ⟨0x875cc, (.ordinary, 0x00458513)⟩,
  ⟨0x875d0, (.ordinary, 0x0080006f)⟩, ⟨0x875d4, (.ordinary, 0x00000513)⟩,
  ⟨0x875d8, (.ordinary, 0xff0a8593)⟩, ⟨0x875dc, (.ordinary, 0x00a5b023)⟩,
  ⟨0x84ec0, (.ordinary, 0xff010113)⟩, ⟨0x84ec4, (.ordinary, 0x00113423)⟩,
  ⟨0x84ec8, (.ordinary, 0x01600693)⟩, ⟨0x84ecc, (.ordinary, 0x00050613)⟩,
  ⟨0x84ed0, (.ordinary, 0x02a6e863)⟩, ⟨0x84ed4, (.ordinary, 0x00060537)⟩,
  ⟨0x84ed8, (.ordinary, 0x46850513)⟩, ⟨0x84edc, (.ordinary, 0x20a64533)⟩,
  ⟨0x84ee0, (.ordinary, 0x00052503)⟩, ⟨0x84ee4, (.ordinary, 0x00050067)⟩,
  ⟨0x84f40, (.ordinary, 0x00000513)⟩, ⟨0x84f44, (.ordinary, 0x00200613)⟩,
  ⟨0x84f48, (.ordinary, 0x00c5a023)⟩, ⟨0x84f4c, (.ordinary, 0x00813083)⟩,
  ⟨0x84f50, (.ordinary, 0x01010113)⟩, ⟨0x84f54, (.ordinary, 0x00008067)⟩,
  ⟨0x84fe8, (.ordinary, 0x00000513)⟩, ⟨0x84fec, (.ordinary, 0x00900613)⟩,
  ⟨0x84ff0, (.ordinary, 0x00c5a023)⟩, ⟨0x84ff4, (.ordinary, 0x00813083)⟩,
  ⟨0x84ff8, (.ordinary, 0x01010113)⟩, ⟨0x84ffc, (.ordinary, 0x00008067)⟩]

def AllocatorTypePC (s : State) : Prop := s.pc ∈ conversionRows.map Row.pc

private def conversionSafe (row : Row) : Bool :=
  match NoCompiler.ISA.RV64.Mixed.decodeFetched row.raw with
  | some (.integer instr) => decide (row.raw.1 = .ordinary ∧ row.raw.2 ≠ 0x73 ∧
      instrDst instr ≠ some 21 ∧ instrDst instr ≠ some 26)
  | _ => false

private theorem conversionRowsSafe : conversionRows.all conversionSafe = true := by decide +kernel

private theorem conversionRowsBound {img : NoCompiler.ISA.RV64.Mixed.Image}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) :
    conversionRows.all (fun r => img.fetch r.pc == some r.raw) = true := by
  have source : conversionRows.all (fun r => Person.Program.Original.imgL.fetch r.pc == some r.raw) = true := by
    rw [Person.Program.Original.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact source
  · apply List.all_eq_true.mpr
    intro row member
    have unchanged : conversionRows.all (fun r =>
      decide (¬ Person.ConvHot.Dc.mem r.pc ∧ ¬ Person.ConvHot.Dq.mem r.pc)) = true := by decide
    have outside := of_decide_eq_true (List.all_eq_true.mp unchanged row member)
    rw [← Person.ConvHot.hfetch _ outside.1 outside.2]
    exact List.all_eq_true.mp source row member

/-- The selected descriptor and live eval record survive the actual
allocator type-conversion and buffer-selection interval for model types 2 and 9. -/
theorem descriptor_survives_conversion {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (run : Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => AllocatorTypePC c.cpu.integer) s t) :
    t.cpu.integer.reg 21 = s.cpu.integer.reg 21 ∧ t.cpu.integer.reg 26 = s.cpu.integer.reg 26 := by
  induction run with
  | refl => exact ⟨rfl, rfl⟩
  | @step a b _ active one _ ih =>
    obtain ⟨row, member, pc⟩ := List.mem_map.mp active
    have verified := List.all_eq_true.mp conversionRowsSafe row member
    unfold conversionSafe at verified
    split at verified
    case _ instr dec =>
      have facts := of_decide_eq_true verified
      have read : img.fetch a.cpu.integer.pc = some row.raw := by
        rw [← pc]
        exact beq_iff_eq.mp (List.all_eq_true.mp (conversionRowsBound image) row member)
      have ordinary : img.fetch a.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
        rw [read]
        intro e
        exact facts.2.1 (congrArg Prod.snd (Option.some.inj e))
      have integer := execInteger_of_bound read dec (NoCompiler.Deployment.Linux.hardware_projection ordinary one).1
      exact ⟨ih.1.trans (execInteger_reg_other integer facts.2.2.1),
        ih.2.trans (execInteger_reg_other integer facts.2.2.2)⟩
    · contradiction

#print axioms descriptor_survives_conversion

namespace SelectDims
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen

def code : Code := ⟨0x875e0, #[0x000d2503#32, 0x40ad05b3#32, 0x0005d603#32, 0x00048513#32, 0xe9866ee3#32, 0x0045d583#32, 0x00048513#32, 0xe80588e3#32, 0x00bd0533#32, 0x00056583#32, 0x00b50533#32, 0x00001097#32, 0xbe0080e7#32]⟩
def domain : Dom := [(0x875e0, 48)]
def cuts : List (Word × Nat) := [(0x8748c, 1), (0x87610, 1)]
def entry : Word := 0x875e0
def fuel : Nat := 13
def tree : Gen.Replay :=
  (.next 0x875e0 0x000d2503 (.next 0x875e4 0x40ad05b3 (.next 0x875e8 0x0005d603 (.next 0x875ec 0x00048513 (.fork 0x875f0 0xe9866ee3 (.stop (some 0x8748c)) (.next 0x875f4 0x0045d583 (.next 0x875f8 0x00048513 (.fork 0x875fc 0xe80588e3 (.stop (some 0x8748c)) (.next 0x87600 0x00bd0533 (.next 0x87604 0x00056583 (.next 0x87608 0x00b50533 (.next 0x8760c 0x00001097 (.stop (some 0x87610))))))))))))))

private def outs := (play code domain cuts fuel entry [] tree).getD []

private def tab : Tm := .rop .add (.var 26) (.rop .mul (.lit (-1)) (.ld .lw (.mvar 0) (.var 26)))
private def len : Tm := .br .bltu (.ld .lhu (.mvar 0) tab) (.var 24)
private def off : Tm := .ld .lhu (.mvar 0) (.rop .add tab (.lit 4))
private def absent : Tm := .br .beq off (.lit 0)
private def addr : Tm := .rop .add (.var 26) off
def dims : Tm := .rop .add addr (.ld .lwu (.mvar 0) addr)

private def validOutput (output : Side × Path) : Bool :=
  let o := output.1
  let p := output.2
  o.mem == .mvar 0 && Gen.get o 21 == .var 21 &&
    ((o.pc == some 0x8748c && Gen.get o 10 == .var 9 &&
       (p.contains (len, true) || p.contains (absent, true))) ||
     (o.pc == some 0x87610 && Gen.get o 10 == dims && Gen.get o 1 == .lit 0x8860c &&
       p.contains (len, false) && p.contains (absent, false)))

private theorem replayChecked : (play code domain cuts fuel entry [] tree).isSome = true := by decide +kernel
private theorem outputsChecked : outs.all validOutput = true := by decide +kernel

private theorem value {s t : State} {o : Side} {term : Tm} (r : Reg)
    (rep : Rep (mach code) 1 (Gen.entryEnv (M := mach code) s) o t)
    (reg : Gen.get o r.val = term) :
    t.reg r = term.W (Gen.entryEnv (M := mach code) s) := by
  have h := rep.2.2.1 r.val r.isLt
  rw [reg] at h
  change NoCompiler.Rel.regN t r.val = _ at h
  simpa only [NoCompiler.Rel.regN, r.isLt, dite_true] using h

structure Result (s t : State) : Prop where
  live : t.exit = none
  mem : t.mem = s.mem
  slot : t.reg 21 = s.reg 21
  dims : t.reg 10 = shapeAt s.mem (s.reg 26)
  target : t.pc = 0x8748c ∨ (t.pc = 0x87610 ∧ t.reg 1 = 0x8860c)

/-- The linked allocator's dimension-selection block implements FlatBuffers
shape lookup and the empty-shape fallback. The non-empty branch reaches
the identity conversion's call instruction. -/
theorem select {s t : State}
    (pc : s.pc = entry) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (empty : s.reg 9 = 0x60b60) (threshold : s.reg 24 = 5)
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) s t) :
    Result s t := by
  let ρ := Gen.entryEnv (M := mach code) s
  have rep : Rep (mach code) 1 ρ (entrySide entry) s :=
    Gen.entrySide_rep (M := mach code) 1 s entry pc live trivial
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨u, _, properties, _, tail, _⟩ := applyPlan
    (fun _ _ h => h) replayChecked rep link (by simp [Path.Holds]) counted
    (Post := Result s) (fun o member hp v represented => by
      have obs := List.all_eq_true.mp outputsChecked o member
      simp only [validOutput, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        List.contains_iff_mem] at obs
      have read : o.1.mem.M ρ = s.mem := by rw [obs.1.1]; rfl
      have preserve := represented.2.2.2.2.1.trans read
      have stack := value 21 represented obs.1.2
      have baseEq : tab.W ρ = s.reg 26 - loadVal .lw s.mem (s.reg 26) := by
        change s.reg 26 + (-1 : Word) * loadVal .lw s.mem (s.reg 26) = _
        change s.reg 26 + (-1#64) * loadVal .lw s.mem (s.reg 26) = _
        rw [← BitVec.neg_eq_neg_one_mul, BitVec.sub_eq_add_neg]
      have lenEq : len.B ρ = ((field16 s.mem (s.reg 26) 0).ult 5) := by
        change (loadVal .lhu s.mem (tab.W ρ)).ult (s.reg 24) = _
        rw [baseEq, threshold]
        unfold field16
        have zero : s.reg 26 - loadVal .lw s.mem (s.reg 26) + (0 : Word) =
            s.reg 26 - loadVal .lw s.mem (s.reg 26) := BitVec.add_zero _
        rw [zero]
      have offEq : off.W ρ = field16 s.mem (s.reg 26) 4 := by
        change loadVal .lhu s.mem (tab.W ρ + 4) = _
        rw [baseEq]
        rfl
      have absentEq : absent.B ρ = (field16 s.mem (s.reg 26) 4 == (0 : Word)) := by
        change (off.W ρ == (0 : Word)) = _
        rw [offEq]
      have addrEq : addr.W ρ = s.reg 26 + field16 s.mem (s.reg 26) 4 := by
        change s.reg 26 + off.W ρ = _
        rw [offEq]
      refine ⟨represented.2.1, preserve, stack, ?_, ?_⟩
      · rcases obs.2 with ⟨⟨_, result⟩, reached⟩ | ⟨⟨⟨⟨_, result⟩, _⟩, hlen⟩, hoff⟩
        · have fallback : field16 s.mem (s.reg 26) 0 < 5 ∨ field16 s.mem (s.reg 26) 4 = 0 := by
            rcases reached with low | missing
            · left
              have cut := hp _ low
              rw [lenEq] at cut
              exact BitVec.ult_iff_toNat_lt.mp cut
            · right
              have cut := hp _ missing
              rw [absentEq] at cut
              exact beq_iff_eq.mp cut
          rw [shapeAt, ite_eq_left fallback]
          exact (value 10 represented result).trans empty
        · have cutLen := hp _ hlen
          have cutOff := hp _ hoff
          rw [lenEq] at cutLen
          rw [absentEq] at cutOff
          have nonempty : ¬ (field16 s.mem (s.reg 26) 0 < 5 ∨ field16 s.mem (s.reg 26) 4 = 0) := by
            intro yes
            rcases yes with low | missing
            · have hit := BitVec.ult_iff_toNat_lt.mpr low
              exact Bool.false_ne_true (cutLen.symm.trans hit)
            · rw [missing] at cutOff
              contradiction
          rw [shapeAt, ite_eq_right nonempty]
          have data := value 10 represented result
          change v.reg 10 = addr.W ρ + loadVal .lwu s.mem (addr.W ρ) at data
          rw [addrEq] at data
          exact data
      · rcases obs.2 with ⟨⟨here, _⟩, _⟩ | ⟨⟨⟨⟨here, _⟩, base⟩, _⟩, _⟩
        · exact Or.inl (pc_of_output represented here)
        · exact Or.inr ⟨pc_of_output represented here, value 1 represented base⟩)
  have outside : ¬ inDom domain u := by
    intro active
    rcases properties.target with here | ⟨here, _⟩
    · exact (by decide : ¬ domain.mem 0x8748c) (here ▸ active.1)
    · exact (by decide : ¬ domain.mem 0x87610) (here ▸ active.1)
  have final := tail.final outside
  subst t
  exact properties

private def readyRow (k : Nat) : Bool := Id.run do
  let pc := entry + BitVec.ofNat 64 (4*k)
  let some i := code.instr pc | return false
  let some succ := staticSuccs pc .ordinary (.integer i) | return false
  return succ.all (fun x => decide (aligned x 4))

private theorem coverage (u : State) (active : inDom domain u) (alignedPc : aligned u.pc 4) :
    ∃ i successors, code.instr u.pc = some i ∧
      staticSuccs u.pc .ordinary (.integer i) = some successors ∧
      ∀ p ∈ successors, aligned p 4 := by
  let dist := (u.pc - entry).toNat
  have size : dist < 48 := by
    simpa [domain, entry, dist, Machine.Dom.mem, Machine.Region.mem] using active.1
  have multiple : dist % 4 = 0 := by
    change u.pc.toNat % 4 = 0 at alignedPc
    unfold dist entry
    bv_omega
  have pc : u.pc = entry + BitVec.ofNat 64 (4 * (dist / 4)) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero multiple)]
    unfold dist
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have ready : (List.range 12).all readyRow = true := by decide +kernel
  have h := List.all_eq_true.mp ready _ (List.mem_range.mpr (by omega : dist / 4 < 12))
  unfold readyRow at h
  simp only [Id.run] at h
  split at h
  · rename_i i instruction
    split at h
    · rename_i successors branches
      exact ⟨i, successors, pc.symm ▸ instruction, pc.symm ▸ branches,
        fun p mem => of_decide_eq_true (List.all_eq_true.mp h p mem)⟩
    · contradiction
  · contradiction

private theorem binding {img : NoCompiler.ISA.RV64.Mixed.Image}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) : bindB img code = true := by
  have hb : bindB Person.Program.Original.imgL code = true := by
    rw [NoCompiler.Deployment.RV64.Elf.bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact hb
  · rw [NoCompiler.Deployment.RV64.Elf.bindB_eq] at hb ⊢
    rw [bindF_congr (g := Person.Program.Original.imgL.fetch), hb]
    intro k hk
    let addr := code.base + BitVec.ofNat 64 (4*k)
    have unchanged : (List.range code.words.size).all (fun k =>
      let p := code.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch addr safe.1 safe.2).symm

theorem process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (empty : s.cpu.integer.reg 9 = 0x60b60) (threshold : s.cpu.integer.reg 24 = 5)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s t) :
    Result s.cpu.integer t.cpu.integer :=
  select pc live link empty threshold
    (Person.Program.Caller.Provenance.bound_aligned_process_run (binding image) coverage run (by rw [pc]; decide))

#print axioms process

end SelectDims

private theorem control_effect {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {raw : BitVec 32} {i : Instr} {result : State}
    (fetch : img.fetch s.cpu.integer.pc = some (.ordinary, raw))
    (noSys : raw ≠ 0x00000073)
    (decode : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, raw) = some (.integer i))
    (effect : NoCompiler.ISA.RV64.Mixed.execInteger .ordinary i s.cpu.integer = some result)
    (step : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    t.cpu.integer = result := by
  have safe : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [fetch]
    exact fun same => noSys (Prod.mk.inj (Option.some.inj same)).2
  have hardware := (NoCompiler.Deployment.Linux.hardware_projection safe step).1
  exact Option.some.inj ((execInteger_of_bound fetch decode hardware).symm.trans effect)

private theorem enter_identity {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x87610) (base : s.cpu.integer.reg 1 = 0x8860c)
    (one : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    t.cpu.integer = (s.cpu.integer.setReg 1 0x87614).setPc 0x881ec := by
  have fetch : img.fetch s.cpu.integer.pc = some (.ordinary, 0xbe0080e7) := by
    rw [pc]
    exact bound_instruction image (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
  refine control_effect fetch (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0xbe0080e7) =
      some (.integer (.jalr 1 1 (-1056))) by decide) ?_ one
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, pc, base]
  rfl

private theorem return_identity {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x881ec) (link : s.cpu.integer.reg 1 = 0x87614)
    (one : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    t.cpu.integer = s.cpu.integer.setPc 0x87614 := by
  have fetch : img.fetch s.cpu.integer.pc = some (.ordinary, 0x00008067) := by
    rw [pc]
    exact bound_instruction image (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
  refine control_effect fetch (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00008067) =
      some (.integer (.jalr 0 1 0)) by decide) ?_ one
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, link, NoCompiler.ISA.RV64.Lowering.setReg_zero]
  rfl

private theorem jump_to_dims_store {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x87614)
    (one : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    t.cpu.integer = s.cpu.integer.setPc 0x8748c := by
  have fetch : img.fetch s.cpu.integer.pc = some (.ordinary, 0xe79ff06f) := by
    rw [pc]
    exact bound_instruction image (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
  refine control_effect fetch (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0xe79ff06f) =
      some (.integer (.jal 0 (-392))) by decide) ?_ one
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, pc, NoCompiler.ISA.RV64.Lowering.setReg_zero]
  rfl

/-- The selector, identity conversion, and store can be consumed as one
actual Linux segment inside an allocation iteration. -/
def InstallDimsPC (s : State) : Prop :=
  inDom SelectDims.domain s ∨ s.pc ∈ ([0x87610, 0x881ec, 0x87614, 0x8748c] : List Word)

private theorem take {σ : Type} {step : σ → σ → Prop} {D : σ → Prop} {s t : σ}
    (run : Core.Run step D s t) (inside : D s) : ∃ u, step s u ∧ Core.Run step D u t := by
  cases run with
  | done outside => contradiction
  | step _ one tail => exact ⟨_, one, tail⟩

private theorem withoutCount {σ : Type} {step : σ → σ → Prop} {D : σ → Prop}
    {s t : σ} {n : Nat} (run : Core.Run.N step D n s t) : Core.Run step D s t := by
  induction run with
  | done outside => exact .done outside
  | step inside one _ ih => exact .step inside one ih

theorem install_dims {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = SelectDims.entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (empty : s.cpu.integer.reg 9 = 0x60b60) (threshold : s.cpu.integer.reg 24 = 5)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => InstallDimsPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x87490 ∧
      loadVal .ld t.cpu.integer.mem (s.cpu.integer.reg 21 - 8) =
        shapeAt s.cpu.integer.mem (s.cpu.integer.reg 26) ∧
      (∀ x, 8 ≤ (x - (s.cpu.integer.reg 21 - 8)).toNat →
        t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨a, _, select, suffix, _, _⟩ :=
    counted.split (inner := fun c : NoCompiler.Deployment.Linux.Config OS => inDom SelectDims.domain c.cpu.integer)
      (fun _ inside => Or.inl inside)
  have computed := SelectDims.process image pc live link empty threshold select
  have finish (u : NoCompiler.Deployment.Linux.Config OS)
      (storePC : u.cpu.integer.pc = 0x8748c)
      (slot : u.cpu.integer.reg 21 = s.cpu.integer.reg 21)
      (dims : u.cpu.integer.reg 10 = shapeAt s.cpu.integer.mem (s.cpu.integer.reg 26))
      (mem : u.cpu.integer.mem = s.cpu.integer.mem)
      (before : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => InstallDimsPC c.cpu.integer) u t) :
      t.cpu.integer.pc = 0x87490 ∧
        loadVal .ld t.cpu.integer.mem (s.cpu.integer.reg 21 - 8) =
          shapeAt s.cpu.integer.mem (s.cpu.integer.reg 26) ∧
        (∀ x, 8 ≤ (x - (s.cpu.integer.reg 21 - 8)).toNat →
          t.cpu.integer.mem x = s.cpu.integer.mem x) := by
    obtain ⟨r, store, rest⟩ := take before (Or.inr (by rw [storePC]; decide))
    obtain ⟨out, wrote, frame⟩ := publish_dims image storePC store
    have outside : ¬ InstallDimsPC r.cpu.integer := by
      intro active
      rcases active with selected | control
      · exact (by decide : ¬ SelectDims.domain.mem 0x87490) (out ▸ selected.1)
      · exact (by decide : ¬ (0x87490 : Word) ∈ [0x87610, 0x881ec, 0x87614, 0x8748c]) (out ▸ control)
    have final := (Core.Run.toN rest).choose_spec.final outside
    subst t
    exact ⟨out, by rw [← slot, wrote, dims], fun x h => (frame x (by rwa [slot])).trans (congrFun mem x)⟩
  rcases computed.target with storePC | ⟨callPC, linkBase⟩
  · exact finish a storePC computed.slot computed.dims computed.mem (withoutCount suffix)
  · obtain ⟨b, enters, rest⟩ := take (withoutCount suffix) (Or.inr (by rw [callPC]; decide))
    have bEq := enter_identity image callPC linkBase enters
    have bPc : b.cpu.integer.pc = 0x881ec := congrArg State.pc bEq
    have bRa : b.cpu.integer.reg 1 = 0x87614 := by
      rw [bEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
    obtain ⟨c, returns, rest⟩ := take rest (Or.inr (by rw [bPc]; decide))
    have cEq := return_identity image bPc bRa returns
    have cPc : c.cpu.integer.pc = 0x87614 := congrArg State.pc cEq
    obtain ⟨d, jumps, rest⟩ := take rest (Or.inr (by rw [cPc]; decide))
    have dEq := jump_to_dims_store image cPc jumps
    refine finish d (congrArg State.pc dEq) ?_ ?_ ?_ rest
    · rw [dEq, State.setPc_reg, cEq, State.setPc_reg, bEq, State.setPc_reg,
        State.reg_setReg_other _ 1 _ 21 (by decide), computed.slot]
    · rw [dEq, State.setPc_reg, cEq, State.setPc_reg, bEq, State.setPc_reg,
        State.reg_setReg_other _ 1 _ 10 (by decide), computed.dims]
    · rw [dEq, State.setPc_mem, cEq, State.setPc_mem, bEq, State.setPc_mem,
        State.setReg_mem, computed.mem]

/-- The real allocator iteration installs the checked model pointer in
the live tensor. The index and tensor address come from its enclosing loop. -/
theorem install_model_dims {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {elfMem : Mem} {k : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (boundImage : elfMem = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
      elfMem = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (pc : s.cpu.integer.pc = SelectDims.entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (empty : s.cpu.integer.reg 9 = 0x60b60) (threshold : s.cpu.integer.reg 24 = 5)
    (index : k < 89) (descriptor : s.cpu.integer.reg 26 = tensorAt elfMem k)
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c → s.cpu.integer.mem a = elfMem a)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => InstallDimsPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x87490 ∧
      loadVal .ld t.cpu.integer.mem (s.cpu.integer.reg 21 - 8) =
        shapeAt elfMem (tensorAt elfMem k) ∧
      (∀ x, 8 ≤ (x - (s.cpu.integer.reg 21 - 8)).toNat →
        t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  obtain ⟨exit, stored, frame⟩ := install_dims image pc live link empty threshold run
  refine ⟨exit, stored.trans ?_, frame⟩
  rw [descriptor]
  exact shape_at_live boundImage index readonly

#print axioms install_model_dims

#print axioms install_dims

#print axioms eval_tensor_lookup
#print axioms publish_dims

open Person.Program.Caller.Provenance Person.Program.Caller.Plans in
/-- The image-derived rank discharges the live GetTensorShape length
obligation at every linked ConvEval call, once the runtime tensor lookup
has established the appropriate model pointer. -/
theorem shape_call_from_model {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {caller : State} {entry returned : NoCompiler.Deployment.Linux.Config OS} {call : HelperCall} {m : Mem} {k : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (boundImage : m = (fun a => (Person.Program.Original.elfL.byte a).getD 0) ∨
      m = (fun a => (Person.ConvHot.elfP.byte a).getD 0))
    (site : call ∈ helperCalls) (target : call.target = 0x909c8)
    (link : HelperEntry call caller entry.cpu.integer)
    (offset : call.outputOffset ≤ 192) (index : k < 89)
    (pointer : loadVal .ld entry.cpu.integer.mem (entry.cpu.integer.reg 11 + 8) = shapeAt m (tensorAt m k))
    (readonly : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x8241c → entry.cpu.integer.mem a = m a)
    (pointerSep : ∀ i < 8, 8 ≤ (entry.cpu.integer.reg 11 + 8 + BitVec.ofNat 64 i -
      (entry.cpu.integer.reg 2 - 8)).toNat)
    (rankSep : ∀ i < 4, 8 ≤ (shapeAt m (tensorAt m k) + BitVec.ofNat 64 i -
      (entry.cpu.integer.reg 2 - 8)).toNat)
    (table : ∀ u, ShapeMemcpyEntry entry.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => Person.Program.Runtime.Memcpy.ShapeCallPC c.cpu) entry returned) :
    returned.cpu.integer.pc = entry.cpu.integer.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow caller returned.cpu.integer := by
  refine Person.Program.Runtime.Memcpy.shape_call_at_site image site target link ?_ table run
  intro _ prepared
  refine length_of_model_shape boundImage index offset prepared pointer ?_ pointerSep rankSep
  intro i hi
  let d := shapeAt m (tensorAt m k)
  obtain ⟨low, high, _⟩ := ranked boundImage index
  have size : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  have add : (d + BitVec.ofNat 64 i).toNat = d.toNat + i := by
    rw [BitVec.toNat_add, size, Nat.mod_eq_of_lt (by change d.toNat + 4 ≤ 0x8241c at high; omega)]
  change entry.cpu.integer.mem (d + BitVec.ofNat 64 i) = m (d + BitVec.ofNat 64 i)
  exact readonly _ (by rw [add]; change 0x10000 ≤ d.toNat at low; omega)
    (by rw [add]; change d.toNat + 4 ≤ 0x8241c at high; omega)

#print axioms shape_call_from_model

/-- Runtime predicate shared by readonly model-backed tensors and
tensors whose dimensions have been copied into writable storage. -/
def EvalTensorRank (memory : Mem) (tensor : Word) : Prop :=
  (loadVal .lw memory (loadVal .ld memory (tensor + 8))).toNat ≤ 4

/-- A bounded live GetEvalTensor lookup inherits the established rank
invariant of its array element at the actual return. -/
theorem eval_tensor_process_rank {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {count : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x896e0) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ EvalLookupPC (s.cpu.integer.setPc (s.cpu.integer.reg 1)))
    (index : (s.cpu.integer.reg 11).toNat < count)
    (ranks : ∀ i < count, EvalTensorRank s.cpu.integer.mem
      (24 * BitVec.ofNat 64 i + lookupTensorBase s.cpu.integer))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => EvalLookupPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧
      EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 10) ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by
  obtain ⟨returned, obj, mem, sp, _⟩ := eval_tensor_process image entry live link outsideLink run
  have rank := ranks (s.cpu.integer.reg 11).toNat index
  have atWord : BitVec.ofNat 64 (s.cpu.integer.reg 11).toNat = s.cpu.integer.reg 11 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [atWord] at rank
  exact ⟨returned, mem.symm ▸ (obj.symm ▸ rank), mem, sp⟩

#print axioms eval_tensor_process_rank

open Person.Program.Caller.Plans Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame in
def EvalContextCallPC (s : State) : Prop :=
  inDom (ContextStub.domain ⟨0x88080, 72, 0x04863303⟩) s ∨ s.pc = 0x8808c ∨ EvalLookupPC s

open Person.Program.Caller.Plans Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame in
/-- Resolve the live MicroInterpreterContext vtable and carry the rank
from the selected eval record through the virtual call back to ConvEval. -/
theorem context_eval_tensor_rank {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → NoCompiler.Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {obj : Word} {count : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x88080) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outsideLink : ¬ EvalContextCallPC (s.cpu.integer.setPc (s.cpu.integer.reg 1)))
    (context : MicroContextLinked s.cpu.integer (s.cpu.integer.reg 10) obj)
    (slotBytes : ∀ j < 8, s.cpu.integer.mem (0x60dc0 + BitVec.ofNat 64 j) =
       (Person.Program.Original.elfL.byte (0x60dc0 + BitVec.ofNat 64 j)).getD 0)
    (index : (s.cpu.integer.reg 11).toNat < count)
    (ranks : ∀ i < count, EvalTensorRank s.cpu.integer.mem
      (24 * BitVec.ofNat 64 i + lookupTensorBase (s.cpu.integer.setReg 10 obj)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => EvalContextCallPC c.cpu.integer) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧
      EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 10) ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by
  let stub : ContextStub := ⟨0x88080, 72, 0x04863303⟩
  have site : stub ∈ contextStubs := by simp [stub, contextStubs]
  obtain ⟨binding, check⟩ := context_stub_effect site pc live link context
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨a, _, prepare, tail, _, _⟩ := n.split
    (inner := fun c : NoCompiler.Deployment.Linux.Config OS => inDom stub.domain c.cpu.integer) (fun _ h => Or.inl h)
  have bound : bindB img stub.code = true :=
    image.elim (fun h => h.symm ▸ binding.1) (fun h => h.symm ▸ binding.2)
  have plain := contiguous_aligned_process_run (n := 3)
    bound (by decide) (by decide +kernel) prepare (by rw [pc]; decide)
  obtain ⟨ready, aLive, aLink, aSP, aIndex⟩ :=
    prefixAtExit plain check (fun u proved current =>
      (by decide : ¬ stub.domain.mem (stub.entry + 12)) (proved.1.pc ▸ current.1))
  have aPc : a.cpu.integer.pc = 0x8808c := ready.pc
  have method : a.cpu.integer.reg 6 = 0x896e0 := by
    rw [ready.target]
    change read64 s.cpu.integer.mem 0x60dc0 = _
    have bytes : readLE s.cpu.integer.mem 0x60dc0 8 =
        readLE (fun a => (Person.Program.Original.elfL.byte a).getD 0) 0x60dc0 8 := readLE_congr slotBytes
    unfold read64
    rw [bytes, context_vtable_slots.2.1]
    rfl
  cases tail with
  | done outside => exact (outside (Or.inr (Or.inl aPc))).elim
  | @step _ _ b _ _ edge tail =>
    have invoke := ordinary_process_effect image aPc (raw := 0x00030067)
      (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
      (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00030067) =
        some (.integer (.jalr 0 6 0)) by decide) (by decide)
      (endState := a.cpu.integer.setPc 0x896e0)
      (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, aPc, method, NoCompiler.ISA.RV64.Lowering.setReg_zero]; rfl) edge
    have bPc : b.cpu.integer.pc = 0x896e0 := congrArg State.pc invoke
    have bLive : b.cpu.integer.exit = none := by rw [invoke, State.setPc_exit, aLive]
    have bLink : b.cpu.integer.reg 1 = s.cpu.integer.reg 1 := by rw [invoke, State.setPc_reg, aLink]
    have bSP : b.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by rw [invoke, State.setPc_reg, aSP]
    have bMem : b.cpu.integer.mem = s.cpu.integer.mem := by rw [invoke, State.setPc_mem, ready.mem]
    have bIndex : b.cpu.integer.reg 11 = s.cpu.integer.reg 11 := by rw [invoke, State.setPc_reg, aIndex]
    have bObj : b.cpu.integer.reg 10 = obj := by rw [invoke, State.setPc_reg, ready.object]
    have array : lookupTensorBase b.cpu.integer = lookupTensorBase (s.cpu.integer.setReg 10 obj) := by
      unfold lookupTensorBase lookupContext
      rw [bMem, bObj, State.setReg_mem, State.reg_setReg_same _ _ _ (by decide)]
    obtain ⟨v, _, lookup, rest, _, _⟩ := tail.split
      (inner := fun c : NoCompiler.Deployment.Linux.Config OS => EvalLookupPC c.cpu.integer) (fun _ h => Or.inr (Or.inr h))
    have block := eval_tensor_process_rank image bPc bLive (by rwa [bLink])
      (by
        unfold EvalLookupPC
        rw [State.setPc_pc, bLink]
        exact fun h => outsideLink (Or.inr (Or.inr h)))
      (by rwa [bIndex]) (fun i hi => bMem.symm ▸ (array.symm ▸ ranks i hi)) lookup
    have endPc := block.1.trans bLink
    have outside : ¬ EvalContextCallPC v.cpu.integer := by
      intro h
      apply outsideLink
      rcases h with entry | call | lookup
      · exact Or.inl ⟨endPc ▸ entry.1, live⟩
      · exact Or.inr (Or.inl (endPc.symm.trans call))
      · unfold EvalLookupPC at lookup
        rw [endPc] at lookup
        exact Or.inr (Or.inr lookup)
    have finish := rest.final outside
    subst t
    exact ⟨endPc, block.2.1, block.2.2.1.trans bMem, block.2.2.2.trans bSP⟩

#print axioms context_eval_tensor_rank

end Person.Program.Tensor.Shape
