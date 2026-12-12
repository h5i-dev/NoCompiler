import Person.Program.Tensor.Shape
open NoCompiler.ISA.RV64.Rel

namespace Person.Program.Tensor.WritableDims

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

def code : Code := ⟨0x90a84, #[0x00952023#32, 0x02a9b023#32, 0x00a93423#32, 0x02905263#32, 0x00458593#32, 0x00450513#32, 0x0005a603#32, 0x00c52023#32, 0x00458593#32, 0xfff48493#32, 0x00450513#32, 0xfe0496e3#32]⟩
def domain : Dom := [(0x90a84, 48)]
def cuts : List (Word × Nat) := [(0x90a9c, 5), (0x90ab4, 1)]
def entry : Word := 0x90a84
def fuel : Nat := 64
private def copyLoop : Nat → Gen.Replay
  | 0 => .stop (some 0x90a9c)
  | n + 1 =>
    .next 0x90a9c 0x0005a603 (.next 0x90aa0 0x00c52023
      (.next 0x90aa4 0x00458593 (.next 0x90aa8 0xfff48493
        (.next 0x90aac 0x00450513 (.fork 0x90ab0 0xfe0496e3
          (copyLoop n) (.stop (some 0x90ab4)))))))

def tree : Gen.Replay :=
  .next 0x90a84 0x00952023 (.next 0x90a88 0x02a9b023
    (.next 0x90a8c 0x00a93423 (.fork 0x90a90 0x02905263 (.stop (some 0x90ab4))
      (.next 0x90a94 0x00458593 (.next 0x90a98 0x00450513 (copyLoop 4))))))

private def headMem : Tm :=
  let start := Tm.st 4 (.mvar 0) (.var 10) (.var 9)
  let tensor := Tm.st 8 start (.rop .add (.var 19) (.lit 32)) (.var 10)
  .st 8 tensor (.rop .add (.var 18) (.lit 8)) (.var 10)

private def writesAfter (root : Tm) : Tm → Option (List (Tm × Nat))
  | .st n mem addr data =>
      if .st n mem addr data == root then some [] else
        (writesAfter root mem).map (fun tail => (addr, n) :: tail)
  | t => if t == root then some [] else none

private theorem memory_prefix {ρ : Env} {root : Tm} {x : Word} :
    ∀ (term : Tm) {writes},
      writesAfter root term = some writes →
      (∀ (p : Tm × Nat), p ∈ writes → p.2 ≤ (x - p.1.W ρ).toNat) →
      term.M ρ x = root.M ρ x := by
  intro term
  induction term <;> intro writes good preserved
  all_goals try (
    simp only [writesAfter] at good
    split at good
    · rename_i e
      rw [beq_iff_eq.mp e]
    · contradiction)
  case st size mem addr data ih _ _ =>
    simp only [writesAfter] at good
    split at good
    · rename_i e
      rw [beq_iff_eq.mp e]
    · obtain ⟨rest, existsRest, rfl⟩ := Option.map_eq_some_iff.mp good
      rw [show (Tm.st size mem addr data).M ρ = writeLE (mem.M ρ) (addr.W ρ) (data.W ρ).toNat size by rfl,
        Machine.writeLE_other _ _ _ _ _ (preserved _ (List.mem_cons_self ..))]
      exact ih existsRest (fun p h => preserved p (List.mem_cons_of_mem _ h))

private def offsets : List Nat := [4, 8, 12, 16]
private def writeTerms : List (Tm × Nat) :=
  offsets.map fun j => (.rop .add (.var 10) (.lit (BitVec.ofNat 64 j)), 4)

private def positive : Tm := .br .blt (.lit 0) (.var 9)
private def counted (n : Nat) : Tm :=
  .br .beq (.rop .add (.var 9) (.lit (-(BitVec.ofNat 64 n)))) (.lit 0)

private def outs := (play code domain cuts fuel entry [] tree).getD []

private def exits (o : Side × Path) : Bool :=
  match writesAfter headMem o.1.mem with
  | none => false
  | some writes =>
    writes.all writeTerms.contains &&
      (o.1.pc == some 0x90ab4 ||
        (o.1.pc == some 0x90a9c && o.2.contains (positive, true) &&
          [1, 2, 3, 4].all (fun j => o.2.contains (counted j, false))))

private theorem replayChecked : (play code domain cuts fuel entry [] tree).isSome = true := by decide +kernel
private theorem exitsChecked : outs.all exits = true := by decide +kernel

private theorem cannot_continue {s : State} {p : Path}
    (rank : (s.reg 9).toNat ≤ 4)
    (positivePath : (positive, true) ∈ p)
    (all : [1, 2, 3, 4].all (fun j => p.contains (counted j, false)) = true)
    (holds : p.Holds (Gen.entryEnv (M := mach code) s)) : False := by
  let k := (s.reg 9).toNat
  by_cases zero : k = 0
  · have h : s.reg 9 = 0 := by
      apply BitVec.eq_of_toNat_eq
      exact zero
    have taken := holds _ positivePath
    change (0 : Word).slt (s.reg 9) = true at taken
    rw [h] at taken
    contradiction
  · have member : k ∈ [1, 2, 3, 4] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      unfold k at *
      omega
    have guard := List.contains_iff_mem.mp (List.all_eq_true.mp all _ member)
    have exit := holds _ guard
    change (s.reg 9 + (-BitVec.ofNat 64 k) == (0 : Word)) = false at exit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_neg_eq_sub, BitVec.sub_self] at exit
    contradiction

private theorem safePayload {s : State} {x : Word}
    (p : Tm × Nat) (part : p ∈ writeTerms)
    (far : 20 ≤ (x - s.reg 10).toNat) :
    p.2 ≤ (x - p.1.W (Gen.entryEnv (M := mach code) s)).toNat := by
  obtain ⟨j, member, rfl⟩ := List.mem_map.mp part
  have fit : j + 4 ≤ 20 := by
    simp [offsets] at member
    omega
  have index : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)]
  change 4 ≤ (x - (s.reg 10 + BitVec.ofNat 64 j)).toNat
  bv_omega

private theorem safeRank {s : State} {i : Nat} (hi : i < 4)
    (p : Tm × Nat) (part : p ∈ writeTerms) :
    p.2 ≤ (s.reg 10 + BitVec.ofNat 64 i - p.1.W (Gen.entryEnv (M := mach code) s)).toNat := by
  obtain ⟨j, member, rfl⟩ := List.mem_map.mp part
  have fit : 4 ≤ j ∧ j + 4 ≤ 20 := by
    simp [offsets] at member
    omega
  have outIndex : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)]
  have inIndex : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  change 4 ≤ (s.reg 10 + BitVec.ofNat 64 i - (s.reg 10 + BitVec.ofNat 64 j)).toNat
  bv_omega

private theorem installed_rank (s : State) (rank : (s.reg 9).toNat ≤ 4)
    (tensorSep : ∀ i < 4, 8 ≤ (s.reg 10 + BitVec.ofNat 64 i - (s.reg 19 + 32)).toNat)
    (evalSep : ∀ i < 4, 8 ≤ (s.reg 10 + BitVec.ofNat 64 i - (s.reg 18 + 8)).toNat) :
    loadVal .lw (headMem.M (Gen.entryEnv (M := mach code) s)) (s.reg 10) = s.reg 9 := by
  unfold loadVal
  change (BitVec.ofNat 32 (readLE
    (writeLE (writeLE (writeLE s.mem (s.reg 10) (s.reg 9).toNat 4)
      (s.reg 19 + 32) (s.reg 10).toNat 8) (s.reg 18 + 8) (s.reg 10).toNat 8) (s.reg 10) 4)).signExtend 64 = _
  rw [readLE_writeLE_out _ _ _ _ evalSep, readLE_writeLE_out _ _ _ _ tensorSep]
  have read := readLE_writeLE_in s.mem (s.reg 10) (s.reg 9).toNat
    (by decide : 0 + 4 ≤ 4) (by decide)
  have address : s.reg 10 + BitVec.ofNat 64 0 = s.reg 10 := BitVec.add_zero _
  rw [address] at read
  rw [read]
  simp only [Nat.pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt (by omega : (s.reg 9).toNat < 256^4)]
  let x := BitVec.ofNat 32 (s.reg 9).toNat
  change x.signExtend 64 = _
  have fit : x.toNat = (s.reg 9).toNat := by
    unfold x
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (s.reg 9).toNat < 2^32)]
  have msb : x.msb = false := by
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    rw [fit]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, fit, Nat.mod_eq_of_lt (s.reg 9).isLt])

private theorem installed_pointer (s : State) :
    loadVal .ld (headMem.M (Gen.entryEnv (M := mach code) s)) (s.reg 18 + 8) = s.reg 10 := by
  let m := writeLE (writeLE s.mem (s.reg 10) (s.reg 9).toNat 4) (s.reg 19 + 32) (s.reg 10).toNat 8
  unfold loadVal read64
  change BitVec.ofNat 64 (readLE (writeLE m (s.reg 18 + 8) (s.reg 10).toNat 8) (s.reg 18 + 8) 8) = _
  have read := readLE_writeLE_in m (s.reg 18 + 8) (s.reg 10).toNat
    (by decide : 0 + 8 ≤ 8) (by decide)
  have address : s.reg 18 + 8 + BitVec.ofNat 64 0 = s.reg 18 + 8 := BitVec.add_zero _
  rw [address] at read
  rw [read]
  simp only [Nat.pow_zero, Nat.div_one]
  rw [show (256 : Nat)^8 = 2^64 by decide, Nat.mod_eq_of_lt (s.reg 10).isLt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The actual linked writable-copy loop preserves the small rank in its
new header and changes the live eval tensor to that header. -/
theorem copy_rank {s t : State}
    (pc : s.pc = entry) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (rank : (s.reg 9).toNat ≤ 4)
    (tensorSep : ∀ i < 4, 8 ≤ (s.reg 10 + BitVec.ofNat 64 i - (s.reg 19 + 32)).toNat)
    (evalSep : ∀ i < 4, 8 ≤ (s.reg 10 + BitVec.ofNat 64 i - (s.reg 18 + 8)).toNat)
    (payloadSep : ∀ i < 8, 20 ≤ (s.reg 18 + 8 + BitVec.ofNat 64 i - s.reg 10).toNat)
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) s t) :
    t.pc = 0x90ab4 ∧ loadVal .ld t.mem (s.reg 18 + 8) = s.reg 10 ∧
      loadVal .lw t.mem (s.reg 10) = s.reg 9 := by
  let ρ := Gen.entryEnv (M := mach code) s
  have rep := Gen.entrySide_rep (M := mach code) 1 s entry pc live trivial
  obtain ⟨_, countedRun⟩ := Core.Run.toN run
  obtain ⟨u, _, post, _, tail, _⟩ := applyPlan (fun _ _ h => h)
    replayChecked rep link (by simp [Path.Holds]) countedRun
    (Post := fun v => v.pc = 0x90ab4 ∧ loadVal .ld v.mem (s.reg 18 + 8) = s.reg 10 ∧
      loadVal .lw v.mem (s.reg 10) = s.reg 9)
    (fun o member hp v represented => by
      have shape := List.all_eq_true.mp exitsChecked o member
      unfold exits at shape
      split at shape
      · contradiction
      · rename_i writes exactWrites
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at shape
        rcases shape with ⟨all, pc | ⟨⟨_, branch⟩, counted⟩⟩
        · have representedMem := represented.2.2.2.2.1
          have frame (x : Word) (separate : ∀ (p : Tm × Nat), p ∈ writeTerms → p.2 ≤ (x - p.1.W ρ).toNat) :
              v.mem x = headMem.M ρ x := by
            change v.mem = o.1.mem.M ρ at representedMem
            rw [representedMem]
            exact memory_prefix _ exactWrites (fun p h => separate p
              (List.contains_iff_mem.mp (List.all_eq_true.mp all _ h)))
          exact ⟨pc_of_output represented pc,
            (loadVal_congr .ld (readLE_congr fun i hi => frame _ (fun p pr => safePayload p pr (payloadSep i hi)))).trans
              (installed_pointer s),
            (loadVal_congr .lw (readLE_congr fun i hi => frame _ (fun p pr => safeRank hi p pr))).trans
              (installed_rank s rank tensorSep evalSep)⟩
        · exact (cannot_continue rank branch counted hp).elim)
  have outside : ¬ inDom domain u := fun active =>
    (by decide : ¬ domain.mem 0x90ab4) (post.1 ▸ active.1)
  have final := tail.final outside
  subst t
  exact post

private theorem elfBinding {img : NoCompiler.ISA.RV64.Mixed.Image}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) : bindB img code = true := by
  have source : bindB Person.Program.Original.imgL code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact source
  · rw [bindB_eq] at source ⊢
    rw [bindF_congr (g := Person.Program.Original.imgL.fetch), source]
    intro k hk
    let addr := code.base + BitVec.ofNat 64 (4*k)
    have unchanged : (List.range code.words.size).all (fun k =>
      let p := code.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch addr safe.1 safe.2).symm

/-- Lift the checked writable-copy body to the real process, starting when
the allocator returns fresh writable storage. The caller supplies the
existing rank in s1 and separation from the two tensor pointer fields. -/
theorem copy_rank_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (rank : (s.cpu.integer.reg 9).toNat ≤ 4)
    (tensorSep : ∀ i < 4, 8 ≤ (s.cpu.integer.reg 10 + BitVec.ofNat 64 i -
      (s.cpu.integer.reg 19 + 32)).toNat)
    (evalSep : ∀ i < 4, 8 ≤ (s.cpu.integer.reg 10 + BitVec.ofNat 64 i -
      (s.cpu.integer.reg 18 + 8)).toNat)
    (payloadSep : ∀ i < 8, 20 ≤ (s.cpu.integer.reg 18 + 8 + BitVec.ofNat 64 i -
      s.cpu.integer.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x90ab4 ∧ Person.Program.Tensor.Shape.EvalTensorRank t.cpu.integer.mem (s.cpu.integer.reg 18) := by
  have base := Person.Program.Caller.Provenance.contiguous_aligned_process_run (n := 12)
    (elfBinding image) (by decide) (by decide +kernel) run (by rw [pc]; decide)
  obtain ⟨done, ptr, count⟩ := copy_rank pc live link rank tensorSep evalSep payloadSep base
  refine ⟨done, ?_⟩
  unfold Person.Program.Tensor.Shape.EvalTensorRank
  rwa [ptr, count]

private theorem reshape_store {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {pc : Word} {word : BitVec 32} {base src : Reg} {offset : BitVec 12}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (atPc : s.cpu.integer.pc = pc)
    (fetched : Person.Program.Original.imgL.fetch pc = some (.ordinary, word))
    (outsideConv : ¬ Person.ConvHot.Dc.mem pc) (outsideRequant : ¬ Person.ConvHot.Dq.mem pc)
    (notSys : word ≠ 0x00000073)
    (decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, word) =
      some (.integer (.store .sw base src offset)))
    (edge : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    t.cpu.integer.mem = writeLE s.cpu.integer.mem (ea s.cpu.integer base offset)
      (s.cpu.integer.reg src).toNat 4 := by
  have bound : img.fetch s.cpu.integer.pc = some (.ordinary, word) := by
    rw [atPc]
    rcases image with rfl | rfl
    · exact fetched
    · exact (Person.ConvHot.hfetch _ outsideConv outsideRequant).symm.trans fetched
  have safe : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [bound]
    exact fun bad => notSys (Prod.mk.inj (Option.some.inj bad)).2
  have hw := (NoCompiler.Deployment.Linux.hardware_projection safe edge).1
  have effect := NoCompiler.ISA.RV64.Rel.MixedBlock.execInteger_of_bound bound decoded hw
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec] at effect
  split at effect
  · have state := (Option.some.inj effect).symm
    rw [state, State.setPc_mem, State.setPc_mem, State.setMem_mem]
    rfl
  · cases effect

/-- Reshape's inferred-dimension store changes the payload at offset four
but preserves the live rank header. -/
theorem inferred_dimension_keeps_rank {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {tensor dims : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x924d0) (dst : s.cpu.integer.reg 10 = dims)
    (pointer : loadVal .ld s.cpu.integer.mem (tensor + 8) = dims)
    (rank : Person.Program.Tensor.Shape.EvalTensorRank s.cpu.integer.mem tensor)
    (separate : ∀ i < 8, 4 ≤ (tensor + 8 + BitVec.ofNat 64 i - (dims + 4)).toNat)
    (edge : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    Person.Program.Tensor.Shape.EvalTensorRank t.cpu.integer.mem tensor := by
  have writes := reshape_store image pc (word := 0x00b52223)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00b52223) =
      some (.integer (.store .sw 10 11 4)) by decide) edge
  have addr : ea s.cpu.integer 10 4 = dims + 4 := by
    unfold ea
    rw [dst]
    rfl
  rw [addr] at writes
  apply Person.Program.Tensor.Shape.EvalTensorRank.transport rank
  · intro i hi
    rw [writes]
    exact Machine.writeLE_other _ _ _ _ _ (separate i hi)
  · intro i hi
    dsimp only
    rw [pointer, writes]
    apply Machine.writeLE_other
    have index : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    bv_omega

/-- Reshape's legacy scalar branch sets the rank to zero. It retains the
existing eval tensor's dimension pointer when the pointer slot is disjoint. -/
theorem scalar_dimension_has_rank_zero {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {tensor dims : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x92580) (dst : s.cpu.integer.reg 11 = dims)
    (pointer : loadVal .ld s.cpu.integer.mem (tensor + 8) = dims)
    (separate : ∀ i < 8, 4 ≤ (tensor + 8 + BitVec.ofNat 64 i - dims).toNat)
    (edge : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    Person.Program.Tensor.Shape.EvalTensorRank t.cpu.integer.mem tensor := by
  have writes := reshape_store image pc (word := 0x0005a023)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x0005a023) =
      some (.integer (.store .sw 11 0 0)) by decide) edge
  have addr : ea s.cpu.integer 11 0 = dims := by
    unfold ea
    rw [dst, show (0 : BitVec 12).signExtend 64 = 0 by rfl]
    exact BitVec.add_zero _
  rw [addr, State.reg_zero] at writes
  have ref : loadVal .ld t.cpu.integer.mem (tensor + 8) = dims := by
    apply Eq.trans _ pointer
    exact loadVal_congr .ld (readLE_congr fun i hi => by
      rw [writes]
      exact Machine.writeLE_other _ _ _ _ _ (separate i hi))
  unfold Person.Program.Tensor.Shape.EvalTensorRank
  rw [ref, writes]
  change ((BitVec.ofNat 32 (readLE (writeLE s.cpu.integer.mem dims 0 4) dims 4)).signExtend 64).toNat ≤ 4
  have read := readLE_writeLE_in s.cpu.integer.mem dims 0 (by decide : 0 + 4 ≤ 4) (by decide)
  have address : dims + BitVec.ofNat 64 0 = dims := BitVec.add_zero _
  rw [address] at read
  rw [read]
  decide

#print axioms inferred_dimension_keeps_rank
#print axioms scalar_dimension_has_rank_zero

#print axioms copy_rank_process
#print axioms copy_rank

end Person.Program.Tensor.WritableDims
