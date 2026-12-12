import Person.Program.Tensor.Shape
open NoCompiler.ISA.RV64.Rel

namespace Person.Program.Tensor.EvalPrefix

open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Program.Caller.Provenance Person.Program.Caller.Plans Person.Program.Tensor.EvalFrame
open Person.Program.Runtime.Memcpy Person.Program.Tensor.Shape

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def localPc (s : State) : Prop := PrefixPC s.pc ∨ HelperPC s.pc

def boundary (s : State) : Prop := localPc s ∨ s.pc = 0x909c8 ∨ s.pc = 0x8dd8c

def domain (s : NoCompiler.ISA.RV64.Mixed.State) : Prop := localPc s.integer ∨ ShapeCallPC s ∨ QuantizedPC s.integer

private def addresses (base : Word) (n : Nat) : List Word :=
  (List.range n).map (fun k => base + BitVec.ofNat 64 (4*k))

private def localWords : List Word :=
  addresses 0x8b900 312 ++ helperSlices.flatMap (fun r => addresses r.1 r.2)

private theorem localWords_correct {s : State} : s.pc ∈ localWords ↔ localPc s := by
  unfold localWords addresses localPc PrefixPC HelperPC
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, eq_comm]
  rfl

private def nestedWord (pc : Word) : Bool :=
  decide (ShapeEnter.domain.mem pc ∨ pc = 0x909f4) ||
    isMemcpyPC pc || decide (pc ∈ ([0xc9ab0, 0x909f8, 0x909fc, 0x90a00, 0x90a10] : List Word)) ||
    decide (QuantizedSetup.domain.mem pc ∨ pc = 0x8dde8 ∨ RuntimePadding.domain.mem pc ∨
      pc = 0x90a2c ∨ QuantizedRestore.domain.mem pc)

private theorem nestedWord_shape {s : NoCompiler.ISA.RV64.Mixed.State} (call : ShapeCallPC s) : nestedWord s.integer.pc = true := by
  unfold nestedWord
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases call with enter | memcpyCall | body | memcpyRet | resumed | normalRet | nullRet
  · exact Or.inl (Or.inl (Or.inl (Or.inl enter.1)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr memcpyCall)))
  · exact Or.inl (Or.inl (Or.inr (List.contains_iff_mem.mpr body.1)))
  · exact Or.inl (Or.inr (by simp [memcpyRet]))
  · have wherePc : s.integer.pc ∈ ([0x909f8, 0x909fc] : List Word) := resumed
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at wherePc
    rcases wherePc with h | h <;> exact Or.inl (Or.inr (by simp [h]))
  · exact Or.inl (Or.inr (by simp [normalRet]))
  · exact Or.inl (Or.inr (by simp [nullRet]))

private theorem nestedWord_quantized {s : State} (call : QuantizedPC s) : nestedWord s.pc = true := by
  unfold nestedWord
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases call with start | padCall | pad | padRet | ready
  · exact Or.inr (Or.inl start.1)
  · exact Or.inr (Or.inr (Or.inl padCall))
  · exact Or.inr (Or.inr (Or.inr (Or.inl pad.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl padRet))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ready.1))))

private def landing (pc : Word) : Bool :=
  localWords.contains pc || pc == 0x909c8 || pc == 0x8dd8c || !nestedWord pc

private theorem landing_correct {s : NoCompiler.ISA.RV64.Mixed.State} (allow : landing s.integer.pc = true)
    (inside : domain s) : boundary s.integer := by
  simp only [landing, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at allow
  rcases allow with ((within | shape) | quantized) | outside
  · exact Or.inl (localWords_correct.mp within)
  · exact Or.inr (Or.inl shape)
  · exact Or.inr (Or.inr quantized)
  · rcases inside with within | shape | quantized
    · exact Or.inl within
    · rw [nestedWord_shape shape] at outside
      contradiction
    · rw [nestedWord_quantized quantized] at outside
      contradiction

noncomputable def localSuccessors (pc : Word) : Option (List Word) := do
  let raw ← fetchG Person.Program.Original.getL 0x8341c pc
  let op ← NoCompiler.ISA.RV64.Mixed.decodeFetched raw
  staticSuccs pc raw.1 op

private theorem checkedLandings :
    localWords.all (fun p => ((localSuccessors p).getD []).all landing) = true := by decide +kernel

/-- Every static ConvEval edge entering the checked domain reaches a valid
proof boundary. Only actual indirect edges need dynamic target provenance. -/
theorem ordinary_target_of_indirect {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {u v : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (start : localPc u.cpu.integer)
    (step : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) u v)
    (inside : domain v.cpu)
    (indirect : localSuccessors u.cpu.integer.pc = none → boundary v.cpu.integer) :
    boundary v.cpu.integer := by
  cases successors : localSuccessors u.cpu.integer.pc with
  | none => exact indirect successors
  | some next =>
    obtain ⟨raw, op, fetched, decoded, targets⟩ :
        ∃ raw op, Person.Program.Original.imgL.fetch u.cpu.integer.pc = some raw ∧
          NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op ∧ staticSuccs u.cpu.integer.pc raw.1 op = some next := by
      unfold localSuccessors at successors
      obtain ⟨raw, f, rest⟩ := Option.bind_eq_some_iff.mp successors
      obtain ⟨op, d, targets⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨raw, op, (congrFun Person.Program.Original.fetchL _).trans f, d, targets⟩
    have currentFetch : img.fetch u.cpu.integer.pc = some raw := by
      rcases image with rfl | rfl
      · exact fetched
      · have ⟨low, high⟩ : ¬ Person.ConvHot.Dc.mem u.cpu.integer.pc ∧ ¬ Person.ConvHot.Dq.mem u.cpu.integer.pc := by
          have all : localWords.all (fun p =>
            decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp all _ (localWords_correct.mpr start))
        exact (Person.ConvHot.hfetch _ low high).symm.trans fetched
    have ordinary : img.fetch u.cpu.integer.pc ≠ some (.ordinary, 0x73) := by
      rw [currentFetch]
      intro eq
      have rawEq := Option.some.inj eq
      subst raw
      have ecall : op = .integer .ecall := Option.some.inj (decoded.symm.trans rfl)
      subst op
      simp [staticSuccs, succI] at targets
    have hw := (NoCompiler.Deployment.Linux.hardware_projection ordinary step).1
    have reaches := step_succ hw currentFetch decoded targets
    have proof := List.all_eq_true.mp checkedLandings _ (localWords_correct.mpr start)
    rw [successors, Option.getD_some] at proof
    exact landing_correct (List.all_eq_true.mp proof _ reaches) inside

#print axioms ordinary_target_of_indirect

section HelperCalls
open NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse

private def prepCode (call : HelperCall) : Code :=
  ⟨call.code.base, call.code.words.extract 0 (call.code.words.size - 1)⟩

private def transferPC (call : HelperCall) : Word :=
  call.code.base + BitVec.ofNat 64 (4 * (call.code.words.size - 1))

private def transferWord (call : HelperCall) : BitVec 32 := call.code.words.back!

private def transferOffset (call : HelperCall) : BitVec 12 :=
  (transferWord call >>> 20).setWidth 12

private def prepDom (call : HelperCall) : Dom :=
  [(call.code.base, 4 * (call.code.words.size - 1))]

private def prepCuts (call : HelperCall) : List (Word × Nat) := [(transferPC call, 1)]

private def prepTree (call : HelperCall) : Gen.Replay :=
  (List.range (call.code.words.size - 1)).foldr (fun k rest =>
    .next (call.code.base + BitVec.ofNat 64 (4*k)) (call.code.words[k]!.setWidth 64) rest)
    (.stop (some (transferPC call)))

private def prepPaths (call : HelperCall) :=
  play (prepCode call) (prepDom call) (prepCuts call) (call.code.words.size - 1) call.code.base [] (prepTree call)

private def prepValue (call : HelperCall) : Tm :=
  .rop .add (.var 2) (.lit (BitVec.ofNat 64 call.outputOffset))

private def prepLink (call : HelperCall) : Word := call.target - (transferOffset call).signExtend 64

/-- The register supplying the second argument at a linked helper site. -/
def helperArgumentRegister (call : HelperCall) : Reg :=
  (call.code.words.toList.findSome? fun word =>
    match NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, word) with
    | some (.integer (.iop .addi rd src imm)) => if rd = 11 ∧ imm = 0 then some src else none
    | _ => none).getD 0

private def prepObservations (call : HelperCall) : Bool :=
  ((prepPaths call).getD []).all fun o =>
    o.1.pc == some (transferPC call) && Gen.get o.1 2 == .var 2 && Gen.get o.1 10 == prepValue call &&
    Gen.get o.1 1 == .lit (prepLink call) && o.1.mem == .mvar 0 &&
    Gen.get o.1 11 == .var (helperArgumentRegister call).val

private theorem prepChecked :
    helperCalls.all (fun c => (prepPaths c).isSome && prepObservations c &&
      (List.range (c.code.words.size - 1)).all (alignedCodeRow (prepCode c)) &&
      decide (aligned c.code.base 4 ∧ aligned c.target 4 ∧ ¬ (prepDom c).mem (transferPC c))) = true := by
  decide +kernel

private noncomputable def linkedPrep (call : HelperCall) : Bool :=
  bindF (fetchG Person.Program.Original.getL 0x8341c) (prepCode call) &&
    (List.range (prepCode call).words.size).all (fun k =>
      let p := call.code.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p))

private theorem prepBinding {img : NoCompiler.ISA.RV64.Mixed.Image} {call : HelperCall}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) (site : call ∈ helperCalls) :
    bindB img (prepCode call) = true := by
  have checked : helperCalls.all linkedPrep = true := by decide +kernel
  have facts := List.all_eq_true.mp checked call site
  simp only [linkedPrep, Bool.and_eq_true] at facts
  have left : bindB Person.Program.Original.imgL (prepCode call) = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    exact facts.1
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Program.Original.imgL.fetch), left]
    intro k hk
    have outside := of_decide_eq_true (List.all_eq_true.mp facts.2 _ (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ outside.1 outside.2).symm

private noncomputable def transferCheck (call : HelperCall) : Bool :=
  (fetchG Person.Program.Original.getL 0x8341c (transferPC call) == some (.ordinary, transferWord call)) &&
    (NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, transferWord call) ==
      some (.integer (.jalr 1 1 (transferOffset call)))) &&
    decide (¬ Person.ConvHot.Dc.mem (transferPC call) ∧ ¬ Person.ConvHot.Dq.mem (transferPC call) ∧
      transferPC call + 4 = call.code.base + BitVec.ofNat 64 (4 * call.code.words.size)) &&
    decide (¬ call.domain.mem call.target)

private theorem transfersChecked : helperCalls.all transferCheck = true := by decide +kernel

/-- The shared call table drives the process proof through each actual
argument setup and exact JALR, with a concrete normal Lean postcondition. -/
theorem helper_entry_with_arg {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {call : HelperCall}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) (site : call ∈ helperCalls)
    (pc : s.cpu.integer.pc = call.code.base) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom call.domain c.cpu.integer) s t) :
    HelperEntry call s.cpu.integer t.cpu.integer ∧
      t.cpu.integer.reg 11 = s.cpu.integer.reg (helperArgumentRegister call) := by
  have cert := List.all_eq_true.mp prepChecked call site
  simp only [Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨⟨⟨plan, obs⟩, alignedRows⟩, alignedBase, alignedTarget, leavesPrep⟩ := cert
  obtain ⟨_, counted⟩ := Core.Run.toN run
  have subset (u : NoCompiler.Deployment.Linux.Config OS) (inside : inDom (prepDom call) u.cpu.integer) :
      inDom call.domain u.cpu.integer := by
    refine ⟨?_, inside.2⟩
    have h := inside.1
    unfold prepDom Machine.Dom.mem at h
    unfold HelperCall.domain Machine.Dom.mem
    simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at h ⊢
    omega
  obtain ⟨a, _, prep, suffix, _, _⟩ := counted.split subset
  have plain := contiguous_aligned_process_run (n := call.code.words.size - 1)
    (prepBinding image site) alignedBase alignedRows prep (pc.symm ▸ alignedBase)
  let Post := fun u : State => u.pc = transferPC call ∧ u.exit = none ∧ u.reg 2 = s.cpu.integer.reg 2 ∧
    u.reg 10 = s.cpu.integer.reg 2 + BitVec.ofNat 64 call.outputOffset ∧ u.reg 1 = prepLink call ∧
    u.mem = s.cpu.integer.mem ∧ u.reg 11 = s.cpu.integer.reg (helperArgumentRegister call)
  have rep := Gen.entrySide_rep (M := mach (prepCode call)) 1 s.cpu.integer call.code.base pc live trivial
  obtain ⟨_, concrete⟩ := Core.Run.toN plain
  have ready : Post a.cpu.integer := by
    obtain ⟨u, _, proved, _, tail, _⟩ := applyPlan (fun _ _ h => h)
      (full := prepCode call) (slice := prepCode call) (D := prepDom call) (cuts := prepCuts call)
      (fuel := call.code.words.size - 1) (entry := call.code.base) (seed := []) (tree := prepTree call)
      plan rep link (by simp [Path.Holds]) concrete (Post := Post)
      (fun o member _ v r => by
        have facts := List.all_eq_true.mp obs _ member
        simp only [Bool.and_eq_true, beq_iff_eq] at facts
        obtain ⟨⟨⟨⟨⟨pc, sp⟩, args⟩, ra⟩, mem⟩, arg⟩ := facts
        have r2 := r.2.2.1 2 (by decide)
        have r10 := r.2.2.1 10 (by decide)
        have r1 := r.2.2.1 1 (by decide)
        have m := r.2.2.2.2.1
        have r11 := r.2.2.1 11 (by decide)
        rw [arg] at r11
        change NoCompiler.Rel.regN v 11 = _ at r11
        simp only [NoCompiler.Rel.regN, show 11 < 32 by decide, dite_true] at r11
        have source : (Tm.var (helperArgumentRegister call).val).W
            (Gen.entryEnv (M := mach (prepCode call)) s.cpu.integer) =
            s.cpu.integer.reg (helperArgumentRegister call) := by
          change Gen.regN (M := mach (prepCode call)) s.cpu.integer (helperArgumentRegister call).val = _
          unfold Gen.regN
          rw [ite_eq_left (helperArgumentRegister call).isLt]
          change NoCompiler.Rel.regN s.cpu.integer (helperArgumentRegister call).val = _
          simp only [NoCompiler.Rel.regN, (helperArgumentRegister call).isLt, dite_true]
        have atActual : v.reg 11 = s.cpu.integer.reg (helperArgumentRegister call) :=
          (congrArg v.reg (Fin.ext rfl)).trans (r11.trans source)
        rw [sp] at r2
        rw [args] at r10
        rw [ra] at r1
        rw [mem] at m
        exact ⟨pc_of_output r pc, r.2.1, r2, r10, r1, m, atActual⟩)
    have outside : ¬ inDom (prepDom call) u := fun h => leavesPrep (proved.1 ▸ h.1)
    rw [tail.final outside]
    exact proved
  obtain ⟨aPc, aLive, aSP, aArgs, aLink, aMem, aInput⟩ := ready
  have facts := List.all_eq_true.mp transfersChecked call site
  simp only [transferCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at facts
  obtain ⟨⟨⟨word, decode⟩, low, high, linkPC⟩, leaves⟩ := facts
  have transferInside : call.domain.mem (transferPC call) := by
    have valid : helperCalls.all (fun h => decide (h.domain.mem (transferPC h))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp valid _ site)
  cases suffix with
  | done inactive => exact (inactive ⟨aPc.symm ▸ transferInside, aLive⟩).elim
  | @step n _ b _ _ edge tail =>
    have origWord : Person.Program.Original.imgL.fetch (transferPC call) = some (.ordinary, transferWord call) := by
      rw [Person.Program.Original.fetchL]
      exact word
    have noEcall : transferWord call ≠ 0x73 := by
      intro eq
      rw [eq] at decode
      cases decode
    have jump := ordinary_process_effect image aPc origWord low high decode noEcall
      (endState := (a.cpu.integer.setReg 1
        (call.code.base + BitVec.ofNat 64 (4 * call.code.words.size))).setPc call.target)
      (by
        simp only [NoCompiler.ISA.RV64.Mixed.execInteger, aPc, aLink, prepLink, BitVec.sub_add_cancel, NoCompiler.ISA.RV64.Mixed.Width.bytes]
        rw [and_not_one_of_aligned alignedTarget, linkPC]
        have half : aligned call.target 2 := by unfold aligned at alignedTarget ⊢; omega
        rw [ite_eq_left half]) edge
    have dest : b.cpu.integer.pc = call.target := congrArg State.pc jump
    have outside : ¬ inDom call.domain b.cpu.integer := fun h => leaves (dest ▸ h.1)
    have finish := tail.final outside
    subst t
    refine ⟨⟨dest, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [jump, State.setPc_exit, State.setReg_exit, aLive]
    · rw [jump, State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide), aSP]
    · rw [jump, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide), aArgs]
    · rw [jump, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
    · rw [jump, State.setPc_mem, State.setReg_mem, aMem]
    · rw [jump, State.setPc_reg, State.reg_setReg_other _ 1 _ 11 (by decide), aInput]

theorem helper_entry_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {call : HelperCall}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) (site : call ∈ helperCalls)
    (pc : s.cpu.integer.pc = call.code.base) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom call.domain c.cpu.integer) s t) :
    HelperEntry call s.cpu.integer t.cpu.integer :=
  (helper_entry_with_arg image site pc live link run).1

#print axioms helper_entry_with_arg

#print axioms helper_entry_process


/-- The quantized helper's local output slot and aligned continuation
follow from the four linked call sequences. -/
theorem quantized_call_args {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {call : HelperCall}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) (site : call ∈ helperCalls)
    (target : call.target = 0x8dd8c)
    (pc : s.cpu.integer.pc = call.code.base) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom call.domain c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x8dd8c ∧ t.cpu.integer.exit = none ∧
      aligned (t.cpu.integer.reg 1) 4 ∧ t.cpu.integer.reg 10 = t.cpu.integer.reg 2 + 192 := by
  have checked : helperCalls.all (fun c => decide
      (aligned (c.code.base + BitVec.ofNat 64 (4 * c.code.words.size)) 4 ∧
        (c.target = 0x8dd8c → c.outputOffset = 192))) = true := by decide
  obtain ⟨alignedOut, offset⟩ := of_decide_eq_true (List.all_eq_true.mp checked _ site)
  have ready := helper_entry_process image site pc live link run
  refine ⟨ready.pc.trans target, ready.live, ready.link.symm ▸ alignedOut, ?_⟩
  rw [ready.args, ready.sp, offset target]
  rfl

#print axioms quantized_call_args

end HelperCalls

/-- Concrete runtime facts feeding the checked GetTensorShape summary. The
call-site pins come from the actual ConvEval argument setup. The heap and
readonly mapping facts come from the interpreter's lifecycle invariant. -/
structure ShapeEvidence (s : State) where
  call : HelperCall
  site : call ∈ helperCalls
  target : call.target = 0x909c8
  args : HelperEntry call s s
  offset : call.outputOffset ≤ 192
  rank : EvalTensorRank s.mem (s.reg 11)
  pointerSep : ∀ i < 8, 8 ≤ (s.reg 11 + 8 + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat
  rankSep : ∀ i < 4, let dims := loadVal .ld s.mem (s.reg 11 + 8)
    8 ≤ (dims + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat
  table : ∀ u, ShapeMemcpyEntry s u →
    ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
    u.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
    48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat

/-- A readonly libc jump-table mapping and disjoint caller allocation
describe the entire memcpy table premise at every actual prepared state. -/
theorem shape_table_of_layout {s u : State}
    (patched : ShapeMemcpyEntry s u)
    (rank : EvalTensorRank s.mem (s.reg 11))
    (pointerSep : ∀ i < 8, 8 ≤ (s.reg 11 + 8 + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat)
    (rankSep : ∀ i < 4, let dims := loadVal .ld s.mem (s.reg 11 + 8)
      8 ≤ (dims + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat)
    (readonly : ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.mem x = (Person.Program.Original.elfL.byte x).getD 0)
    (layout : ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      64 ≤ (x - (s.reg 2 - 64)).toNat ∧ 20 ≤ (x - s.reg 10).toNat) :
    ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
    u.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat := by
  let dims := loadVal .ld s.mem (s.reg 11 + 8)
  let count := loadVal .lw s.mem dims
  have len : u.reg 12 = 4 * count :=
    patched.length_of_dims (dims := dims) (count := count) rfl rfl pointerSep rankSep
  have payload : (u.reg 12).toNat ≤ 16 := by
    change count.toNat ≤ 4 at rank
    rw [len, BitVec.toNat_mul]
    change (4 * count.toNat) % 2^64 ≤ 16
    exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  intro j hj
  let x := (0x7d460 : Word) + BitVec.ofNat 64 j
  have ⟨scratch, output⟩ := layout j hj
  change 20 ≤ (x - s.reg 10).toNat at output
  have closeScratch : 16 ≤ (x - (s.reg 2 - 16)).toNat := by
    have addr : x - (s.reg 2 - 16) = x - (s.reg 2 - 64) - 48 := by bv_omega
    rw [addr]
    change 64 ≤ (x - (s.reg 2 - 64)).toNat at scratch
    bv_omega
  refine ⟨(patched.mem x closeScratch (by omega)).trans (readonly j hj), ?_, ?_⟩
  · rw [patched.sp, BitVec.sub_sub]
    exact Nat.le_trans (by decide) scratch
  · rw [patched.dst, ← BitVec.sub_sub]
    have outside : 16 ≤ (x - s.reg 10 - 4).toNat := by
      change 20 ≤ (x - s.reg 10).toNat at output
      bv_omega
    exact Nat.le_trans payload outside

#print axioms shape_table_of_layout

open Person.Fast.PersonFullUse in
/-- Register provenance and the checked call setup transport the live tensor
rank directly to the reached helper boundary. The remaining premises are
the caller's memory layout and the readonly table used by libc. -/
theorem shape_evidence_of_call {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {call : HelperCall}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) (site : call ∈ helperCalls)
    (target : call.target = 0x909c8)
    (pc : s.cpu.integer.pc = call.code.base) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (rank : EvalTensorRank s.cpu.integer.mem (s.cpu.integer.reg (helperArgumentRegister call)))
    (pointerSep : ∀ i < 8, 8 ≤ (t.cpu.integer.reg 11 + 8 + BitVec.ofNat 64 i -
      (t.cpu.integer.reg 2 - 8)).toNat)
    (rankSep : ∀ i < 4, let dims := loadVal .ld t.cpu.integer.mem (t.cpu.integer.reg 11 + 8)
      8 ≤ (dims + BitVec.ofNat 64 i - (t.cpu.integer.reg 2 - 8)).toNat)
    (table : ∀ u, ShapeMemcpyEntry t.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom call.domain c.cpu.integer) s t) :
    Nonempty (ShapeEvidence t.cpu.integer) := by
  obtain ⟨checked, input⟩ := helper_entry_with_arg image site pc live link run
  have args : HelperEntry call t.cpu.integer t.cpu.integer := by
    refine ⟨checked.pc, checked.live, rfl, ?_, checked.link, rfl⟩
    exact checked.args.trans (congrArg (fun x => x + BitVec.ofNat 64 call.outputOffset) checked.sp.symm)
  have liveRank : EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 11) :=
    checked.mem.symm ▸ (input.symm ▸ rank)
  exact ⟨⟨call, site, target, args, (helper_entry site pc live link).2.1,
    liveRank, pointerSep, rankSep, table⟩⟩

#print axioms shape_evidence_of_call

open Person.Fast.PersonFullUse in
/-- Certify the reached shape call from the live tensor rank, checked
arguments, and memory layout, including the libc table transport. -/
theorem shape_evidence_of_call_layout {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {call : HelperCall}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) (site : call ∈ helperCalls)
    (target : call.target = 0x909c8)
    (pc : s.cpu.integer.pc = call.code.base) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (rank : EvalTensorRank s.cpu.integer.mem (s.cpu.integer.reg (helperArgumentRegister call)))
    (pointerSep : ∀ i < 8, 8 ≤ (t.cpu.integer.reg 11 + 8 + BitVec.ofNat 64 i -
      (t.cpu.integer.reg 2 - 8)).toNat)
    (rankSep : ∀ i < 4, let dims := loadVal .ld t.cpu.integer.mem (t.cpu.integer.reg 11 + 8)
      8 ≤ (dims + BitVec.ofNat 64 i - (t.cpu.integer.reg 2 - 8)).toNat)
    (readonly : ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.cpu.integer.mem x = (Person.Program.Original.elfL.byte x).getD 0)
    (layout : ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      64 ≤ (x - (t.cpu.integer.reg 2 - 64)).toNat ∧ 20 ≤ (x - t.cpu.integer.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom call.domain c.cpu.integer) s t) :
    Nonempty (ShapeEvidence t.cpu.integer) := by
  obtain ⟨checked, input⟩ := helper_entry_with_arg image site pc live link run
  have liveRank : EvalTensorRank t.cpu.integer.mem (t.cpu.integer.reg 11) :=
    checked.mem.symm ▸ (input.symm ▸ rank)
  have mapped : ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      t.cpu.integer.mem x = (Person.Program.Original.elfL.byte x).getD 0 := by
    rw [checked.mem]
    exact readonly
  exact shape_evidence_of_call image site target pc live link rank pointerSep rankSep
    (fun _ pre => shape_table_of_layout pre liveRank pointerSep rankSep mapped layout) run

#print axioms shape_evidence_of_call_layout

private def continuation (c : HelperCall) := c.code.base + BitVec.ofNat 64 (4 * c.code.words.size)

private def continuationCheck (c : HelperCall) : Bool :=
  let k := (continuation c - 0x8b900).toNat / 4
  decide ((k < 312 ∧ continuation c = 0x8b900 + BitVec.ofNat 64 (4*k)) ∨ continuation c = 0x8bde0)

private theorem continuation_prefix {c : HelperCall} (site : c ∈ helperCalls) :
    PrefixPC (continuation c) ∨ continuation c = 0x8bde0 := by
  have checked : helperCalls.all continuationCheck = true := by decide +kernel
  have bounds := of_decide_eq_true (List.all_eq_true.mp checked _ site)
  exact bounds.imp (fun good => ⟨_, good.1, good.2⟩) id

private theorem finished_at_conv_setup {s : NoCompiler.ISA.RV64.Mixed.State} (pc : s.integer.pc = 0x8bde0) :
    ¬ domain s := by
  intro active
  rcases active with (regular | helper) | shape | params
  · obtain ⟨k, hi, same⟩ := regular
    rw [pc] at same
    have n : (BitVec.ofNat 64 (4*k)).toNat = 4*k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    bv_omega
  · obtain ⟨r, inside, k, hk, atPc⟩ := helper
    rw [pc] at atPc
    simp only [helperSlices, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp at hk atPc <;>
      have n : (BitVec.ofNat 64 (4*k)).toNat = 4*k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    all_goals bv_omega
  · rcases shape with h | h | h | h | h | h | h
    · exact (by decide : ¬ ShapeEnter.domain.mem 0x8bde0) (pc ▸ h.1)
    · exact (by decide : (0x8bde0 : Word) ≠ 0x909f4) (pc.symm.trans h)
    · have m : isMemcpyPC s.integer.pc = true := List.contains_iff_mem.mpr h.1
      rw [pc] at m
      exact (by decide : isMemcpyPC 0x8bde0 ≠ true) m
    · exact (by decide : (0x8bde0 : Word) ≠ 0xc9ab0) (pc.symm.trans h)
    · unfold ShapeResumePC at h
      rw [pc] at h
      exact (by decide : ¬ (0x8bde0 : Word) ∈ _) h
    · exact (by decide : (0x8bde0 : Word) ≠ 0x90a00) (pc.symm.trans h)
    · exact (by decide : (0x8bde0 : Word) ≠ 0x90a10) (pc.symm.trans h)
  · rcases params with h | h | h | h | h
    · exact (by decide : ¬ QuantizedSetup.domain.mem 0x8bde0) (pc ▸ h.1)
    · exact (by decide : (0x8bde0 : Word) ≠ 0x8dde8) (pc.symm.trans h)
    · exact (by decide : ¬ RuntimePadding.domain.mem 0x8bde0) (pc ▸ h.1)
    · exact (by decide : (0x8bde0 : Word) ≠ 0x90a2c) (pc.symm.trans h)
    · exact (by decide : ¬ QuantizedRestore.domain.mem 0x8bde0) (pc ▸ h.1)

private theorem local_boundary_step {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {u v : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : localPc u.cpu.integer)
    (step : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) u v) :
    KeepsWindow u.cpu.integer v.cpu.integer :=
  process_prefix_frame image (.step pc step (.refl _))

private theorem prefix_steps {σ : Type} {step : σ → σ → Prop} {P Q : σ → Prop} {s t : σ}
    (run : Core.Run step P s t) (sub : ∀ c, P c → Q c) : Core.Steps step Q s t := by
  induction run with
  | done => exact .refl _
  | step active one _ ih => exact .step (sub _ active) one ih

private theorem quantized_exit_local {s : State} (pc : s.pc = 0x8de44) : localPc s := by
  exact Or.inr ⟨(0x8de44, 1), by decide, 0, by decide, pc⟩

/-- Follow the actual ConvEval prefix through its linked helpers and preserve
all bytes outside the combined caller and callee scratch window. -/
theorem preserves_prefix_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b900)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => domain c.cpu) s t)
    (ordinaryTargets : ∀ {u v}, Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => domain c.cpu) s u →
      localPc u.cpu.integer → NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) u v →
      domain v.cpu → boundary v.cpu.integer)
    (tensor : ∀ {u}, Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => domain c.cpu) s u →
      u.cpu.integer.pc = 0x909c8 → Nonempty (ShapeEvidence u.cpu.integer))
    (quantized : ∀ {u}, Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => domain c.cpu) s u →
      u.cpu.integer.pc = 0x8dd8c → u.cpu.integer.exit = none ∧
      aligned (u.cpu.integer.reg 1) 4 ∧ u.cpu.integer.reg 10 = u.cpu.integer.reg 2 + 192) :
    KeepsWindow s.cpu.integer t.cpu.integer ∧
      (∀ x, 368 ≤ (x - (s.cpu.integer.reg 2 - 64)).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  let next := NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall)
  let within := fun c : NoCompiler.Deployment.Linux.Config OS => domain c.cpu
  let Post (u v : State) := KeepsWindow u v ∧
    ∀ x, 368 ≤ (x - (u.reg 2 - 64)).toNat → v.mem x = u.mem x
  have combine {u v w : State} (first : Post u v) (rest : Post v w) : Post u w := by
    refine ⟨first.1.trans rest.1, ?_⟩
    intro x far
    exact (rest.2 x (by rwa [first.1.1])).trans (first.2 x far)
  have consume (n : Nat) : ∀ u, Core.Steps next within s u →
      Core.Run.N next within n u t → (within u → boundary u.cpu.integer) →
      Post u.cpu.integer t.cpu.integer := by
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro u reached path classify
      by_cases active : within u
      · rcases classify active with ordinary | shape | params
        · cases path with
          | done outside => exact (outside active).elim
          | @step k u v _ _ one tail =>
            have reachedV := reached.trans (.step active one (.refl _))
            have rest := smaller k (by omega) v reachedV tail (ordinaryTargets reached ordinary one)
            have footprint := process_prefix_footprint image (.step ordinary one (.refl _))
            refine combine (u := u.cpu.integer) (v := v.cpu.integer)
              ⟨local_boundary_step image ordinary one, ?_⟩ rest
            intro x far
            apply footprint.2
            have ea : x - u.cpu.integer.reg 2 = x - (u.cpu.integer.reg 2 - 64) - 64 := by bv_omega
            rw [ea]
            bv_omega
        · obtain ⟨facts⟩ := tensor reached shape
          have sub (c : NoCompiler.Deployment.Linux.Config OS) (h : ShapeCallPC c.cpu) : within c := Or.inr (Or.inl h)
          obtain ⟨v, m, call, tail, _, shrink⟩ := path.split sub
          have starts : ShapeCallPC u.cpu := Or.inl ⟨by rw [shape]; decide, facts.args.live⟩
          have old := facts.args
          have length (v : State) (prep : ShapeMemcpyEntry u.cpu.integer v) :
              facts.call.outputOffset + 4 + (v.reg 12).toNat ≤ 304 :=
            shape_length_fits prep rfl rfl facts.pointerSep facts.rankSep
              (Nat.le_trans facts.rank (by decide)) facts.offset
          obtain ⟨ret, _, kept, frame⟩ := shape_call_at_site_effect image facts.site facts.target old length facts.table call
          have reachedV := reached.trans (prefix_steps call sub)
          have resumed : within v → boundary v.cpu.integer := by
            intro activeV
            rcases continuation_prefix facts.site with regular | finished
            · exact Or.inl (Or.inl ((ret.trans old.link).symm ▸ regular))
            · exact (finished_at_conv_setup ((ret.trans old.link).trans finished) activeV).elim
          have rest := smaller m (shrink starts) v reachedV tail resumed
          exact combine ⟨kept, frame⟩ rest
        · obtain ⟨live, link, out⟩ := quantized reached params
          have sub (c : NoCompiler.Deployment.Linux.Config OS) (h : QuantizedPC c.cpu.integer) : within c :=
            Or.inr (Or.inr h)
          obtain ⟨v, m, call, tail, _, shrink⟩ := path.split sub
          have starts : QuantizedPC u.cpu.integer := Or.inl ⟨by rw [params]; decide, live⟩
          have kept := quantized_process_frame image params live link call
          have reachedV := reached.trans (prefix_steps call sub)
          have rest := smaller m (shrink starts) v reachedV tail (fun _ =>
            Or.inl (quantized_exit_local kept.pc))
          refine combine ⟨kept.keepsWindow out, ?_⟩ rest
          intro x far
          apply kept.frame
          · have address : x - (u.cpu.integer.reg 2 - 32) =
                x - (u.cpu.integer.reg 2 - 64) - 32 := by bv_omega
            rw [address]
            bv_omega
          · rw [out]
            have address : x - (u.cpu.integer.reg 2 + 192) =
                x - (u.cpu.integer.reg 2 - 64) - 256 := by bv_omega
            rw [address]
            bv_omega
      · have endState := path.final active
        subst t
        exact ⟨⟨rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨n, path⟩ := Core.Run.toN run
  exact consume n s (.refl _) path (fun _ => Or.inl (Or.inl ⟨0, by decide, entry⟩))

/-- Consume a real ConvEval prefix which enters the linked helpers, rather
than verifying a hypothetical schedule of their executions. The proof
splits the actual process run at each helper boundary and transports the
two saved caller words through the checked helper frames. -/
theorem preserves_saved_caller {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b900)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => domain c.cpu) s t)
    (ordinaryTargets : ∀ {u v}, Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => domain c.cpu) s u →
      localPc u.cpu.integer → NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) u v →
      domain v.cpu → boundary v.cpu.integer)
    (tensor : ∀ {u}, Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => domain c.cpu) s u →
      u.cpu.integer.pc = 0x909c8 → Nonempty (ShapeEvidence u.cpu.integer))
    (quantized : ∀ {u}, Core.Steps (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => domain c.cpu) s u →
      u.cpu.integer.pc = 0x8dd8c → u.cpu.integer.exit = none ∧
      aligned (u.cpu.integer.reg 1) 4 ∧ u.cpu.integer.reg 10 = u.cpu.integer.reg 2 + 192) :
    KeepsWindow s.cpu.integer t.cpu.integer :=
  (preserves_prefix_frame image entry run ordinaryTargets tensor quantized).1

#print axioms preserves_prefix_frame

#print axioms preserves_saved_caller

end Person.Program.Tensor.EvalPrefix
