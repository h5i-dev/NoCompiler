import Person.Program.Dispatch.ResolverLookup
open NoCompiler.ISA.RV64.Rel

/-! # Populating the conv node and inserting into the resolver

A successful lookup installed into the node's field (`populate_conv_node`), the resolver's
initializer (the empty live table), and the insertion's stamp (`Stamp`, `finish_insert`). -/

namespace Person.Program.Dispatch.ResolverRegistration
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

def NodePublishPC (s : State) : Prop := s.pc ∈ ([0x8a844, 0x8a848, 0x8a84c] : List Word)

theorem take {σ : Type} {step : σ → σ → Prop} {D : σ → Prop} {s t : σ}
    (run : Core.Run step D s t) (inside : D s) : ∃ u, step s u ∧ Core.Run step D u t := by
  cases run with
  | done outside => exact (outside inside).elim
  | step _ one tail => exact ⟨_, one, tail⟩

/-- A successful live resolver lookup is installed into the actual node
field, including the finalized callback provenance consumed by dispatch. -/
theorem populate_conv_node {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s inner found t : NoCompiler.Deployment.Linux.Config OS} {node : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = Lookup.entry) (live : s.cpu.integer.exit = none)
    (link : s.cpu.integer.reg 1 = 0x8a844)
    (key : s.cpu.integer.reg 11 = 3)
    (size : (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat ≤ 5)
    (registry : Lookup.registeredConv s.cpu.integer)
    (slot : s.cpu.integer.reg 8 = node + 56)
    (lookup : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom Lookup.domain c.cpu.integer) s inner)
    (returned : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) inner found)
    (nonnull : found.cpu.integer.reg 10 ≠ 0)
    (separate : ∀ i < 8, 8 ≤ (found.cpu.integer.reg 10 + 24 + BitVec.ofNat 64 i - (node + 56)).toNat)
    (publish : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => NodePublishPC c.cpu.integer) found t) :
    t.cpu.integer.pc = 0x8a850 ∧ Person.Program.Dispatch.Process.RegisteredNode t.cpu.integer.mem node := by
  obtain ⟨start, _, keepSlot, target⟩ :=
    Lookup.lookup_process image pc live link key size registry lookup returned
  have registered := target.resolve_left nonnull
  obtain ⟨a, move, tail⟩ := take publish (by unfold NodePublishPC; rw [start]; decide)
  have aEq := ordinary_process_effect image start (raw := 0x00050593)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00050593) =
      some (.integer (.iop .addi 11 10 0)) by decide) (by decide)
    (endState := (found.cpu.integer.setReg 11 (found.cpu.integer.reg 10)).setPc 0x8a848)
    (by
      simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, start]
      have register : evalI .addi (found.cpu.integer.reg 10) ((0 : BitVec 12).signExtend 64) = found.cpu.integer.reg 10 :=
        BitVec.add_zero _
      rw [register]
      rfl) move
  have aPc : a.cpu.integer.pc = 0x8a848 := congrArg State.pc aEq
  obtain ⟨b, clear, tail⟩ := take tail (by unfold NodePublishPC; rw [aPc]; decide)
  have bEq := ordinary_process_effect image aPc (raw := 0x00000513)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00000513) =
      some (.integer (.iop .addi 10 0 0)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 10 0).setPc 0x8a84c)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, aPc, State.reg_zero]; rfl) clear
  have bPc : b.cpu.integer.pc = 0x8a84c := congrArg State.pc bEq
  have bSlot : b.cpu.integer.reg 8 = node + 56 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_other _ 10 _ 8 (by decide),
      aEq, State.setPc_reg, State.reg_setReg_other _ 11 _ 8 (by decide), keepSlot, slot]
  have bObj : b.cpu.integer.reg 11 = found.cpu.integer.reg 10 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_other _ 10 _ 11 (by decide),
      aEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  have bMem : b.cpu.integer.mem = found.cpu.integer.mem := by
    rw [bEq, State.setPc_mem, State.setReg_mem, aEq, State.setPc_mem, State.setReg_mem]
  obtain ⟨ret, store, tail⟩ := take tail (by unfold NodePublishPC; rw [bPc]; decide)
  obtain ⟨done, ptr, frame⟩ := Person.Program.Dispatch.Process.publish_node_registration image bPc bSlot store
  have outside : ¬ NodePublishPC ret.cpu.integer := by unfold NodePublishPC; rw [done]; decide
  have final := (Core.Run.toN tail).choose_spec.final outside
  subst t
  refine ⟨done, ?_⟩
  unfold Person.Program.Dispatch.Process.RegisteredNode
  rw [ptr, bObj]
  exact registered_frame registered (fun i hi => (frame _ (separate i hi)).trans (congrFun bMem _))

#print axioms populate_conv_node


/-- The registered table's concrete Conv2D tag forces a successful lookup;
the caller can publish its verified callback without assuming a non-null result. -/
theorem populate_conv_node_present {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s inner found t : NoCompiler.Deployment.Linux.Config OS} {node : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = Lookup.entry) (live : s.cpu.integer.exit = none)
    (link : s.cpu.integer.reg 1 = 0x8a844)
    (key : s.cpu.integer.reg 11 = 3)
    (size : (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat ≤ 5)
    (registry : Lookup.registeredConv s.cpu.integer)
    (slot : s.cpu.integer.reg 8 = node + 56)
    (lookup : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom Lookup.domain c.cpu.integer) s inner)
    (returned : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) inner found)
    (present : ∃ k < (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat,
      loadVal .lw s.cpu.integer.mem (resolverSlot (s.cpu.integer.reg 10) (BitVec.ofNat 64 k) + 40) = 3)
    (nonzero : ∀ k < (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat,
      resolverSlot (s.cpu.integer.reg 10) (BitVec.ofNat 64 k) ≠ 0)
    (separate : ∀ i < 8, 8 ≤ (found.cpu.integer.reg 10 + 24 + BitVec.ofNat 64 i - (node + 56)).toNat)
    (publish : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => NodePublishPC c.cpu.integer) found t) :
    t.cpu.integer.pc = 0x8a850 ∧ Person.Program.Dispatch.Process.RegisteredNode t.cpu.integer.mem node := by
  obtain ⟨_, _, _, _, _, _, result⟩ := Lookup.lookup_tag_process image pc live
    (by rw [link]; decide) size lookup returned
  have discovered : found.cpu.integer.reg 10 ≠ 0 := by
    rcases result with ⟨_, failure⟩ | ⟨k, hk, ptr, _⟩
    · rcases failure with reserved | missing
      · rw [key] at reserved
        contradiction
      · obtain ⟨k, hk, actualTag⟩ := present
        exact (missing k hk (actualTag.trans key.symm)).elim
    · exact ptr.symm ▸ nonzero k hk
  exact populate_conv_node image pc live link key size registry slot lookup returned discovered separate publish

#print axioms populate_conv_node_present

/-- The actual resolver initializer establishes the empty live table before
any builtin is inserted. The unused record bytes may have arbitrary contents. -/
theorem initialize_resolver {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x83588)
    (alignedCount : aligned (s.cpu.integer.reg 2 + 528) 4)
    (step : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) s t) :
    t.cpu.integer.pc = 0x8358c ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      loadVal .lwu t.cpu.integer.mem (t.cpu.integer.reg 2 + 528) = 0 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (t.cpu.integer.reg 2 + 240)) := by
  let addr := s.cpu.integer.reg 2 + 528
  have eq := ordinary_process_effect image pc (raw := 0x20012823)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x20012823) =
      some (.integer (.store .sw 2 0 528)) by decide) (by decide)
    (endState := (s.cpu.integer.setMem (writeLE s.cpu.integer.mem addr 0 4)).setPc 0x8358c)
    (by
      simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, pc, State.reg_zero]
      have align : aligned (ea s.cpu.integer 2 528) StOp.sw.width := alignedCount
      rw [ite_eq_left align]
      rfl) step
  have sp : t.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by rw [eq, State.setPc_reg]; rfl
  have count : loadVal .lwu t.cpu.integer.mem (t.cpu.integer.reg 2 + 528) = 0 := by
    rw [sp, eq, State.setPc_mem]
    change (BitVec.ofNat 64 (readLE (writeLE s.cpu.integer.mem addr 0 4) addr 4)) = 0
    rw [readLE_writeLE_same _ _ _ (by decide)]
    rfl
  refine ⟨congrArg State.pc eq, sp, count, ?_⟩
  unfold Lookup.registeredConv
  intro i hi
  rw [State.reg_setReg_same _ _ _ (by decide)] at hi
  have address : t.cpu.integer.reg 2 + 240 + 288 = t.cpu.integer.reg 2 + 528 := by bv_omega
  rw [address, State.setReg_mem, count] at hi
  exact (Nat.not_lt_zero i hi).elim

#print axioms initialize_resolver

namespace Stamp

private def flagInstruction : AddSite → BitVec 32
  | .avgPool => 0x00100613
  | .conv2d => 0x00300613
  | .depthwise => 0x00400613
  | .reshape => 0x01600613
  | .softmax => 0x01900613

def codeAt (site : AddSite) : Code := ⟨site.stampPC, #[0x21016503, 0x02b505b3, 0x00b605b3,
  flagInstruction site, 0x02c5a423, 0x0015051b, 0x20a12823]⟩

def stampDomain (site : AddSite) : Dom := [(site.stampPC, 28)]
private def cutsAt (site : AddSite) : List (Word × Nat) := [(site.finishedPC, 1)]

def domain := stampDomain .conv2d

def tree (site : AddSite) : Gen.Replay :=
  let code := codeAt site
  (List.range code.words.size).foldr (fun k rest =>
    .next (code.base + BitVec.ofNat 64 (4*k)) (code.words[k]!.setWidth 64) rest)
    (.stop (some site.finishedPC))

private def counterAddr : Tm := .rop .add (.var 2) (.lit 528)
def count : Tm := .ld .lwu (.mvar 0) counterAddr
private def flagAddr : Tm := .rop .add (.rop .add (.var 12) (.rop .mul (.var 11) count)) (.lit 40)
private def newMem (site : AddSite) : Tm :=
  .st 4 (.st 4 (.mvar 0) flagAddr (.lit site.tag)) counterAddr
    (.rwop .addw (.rop .add count (.lit 1)) (.lit 0))

private def paths (site : AddSite) :=
  play (codeAt site) (stampDomain site) (cutsAt site) 12 site.stampPC [] (tree site)

theorem checked (site : AddSite) : (paths site).isSome = true := by
  cases site <;> decide +kernel

private theorem exits (site : AddSite) :
    ((paths site).getD []).all (fun o => o.1.pc == some site.finishedPC && o.1.mem == newMem site) = true := by
  cases site <;> decide +kernel

private theorem stamp_replay {site : AddSite} {s t : State}
    (pc : s.pc = site.stampPC) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf (codeAt site)) (inDom (stampDomain site)) s t) :
    t.pc = site.finishedPC ∧ t.mem = (newMem site).M (Gen.entryEnv (M := mach (codeAt site)) s) := by
  have rep := Gen.entrySide_rep (M := mach (codeAt site)) 1 s site.stampPC pc live trivial
  obtain ⟨_, count⟩ := Core.Run.toN run
  obtain ⟨mid, _, atExit, _, tail, _⟩ := applyPlan (fun _ _ h => h) (checked site) rep link
    (by simp [Path.Holds]) count
    (Post := fun v => v.pc = site.finishedPC ∧ v.mem = (newMem site).M (Gen.entryEnv (M := mach (codeAt site)) s))
    (fun o member _ v result => by
      have cert := List.all_eq_true.mp (exits site) o member
      simp only [Bool.and_eq_true, beq_iff_eq] at cert
      have mem := result.2.2.2.2.1
      rw [cert.2] at mem
      exact ⟨pc_of_output result cert.1, mem⟩)
  have endCode : ¬ (stampDomain site).mem site.finishedPC := by cases site <;> decide
  have outside : ¬ inDom (stampDomain site) mid := fun active => endCode (atExit.1 ▸ active.1)
  have done := tail.final outside
  subst t
  exact atExit

private theorem bindStamp {img : NoCompiler.ISA.RV64.Mixed.Image} (site : AddSite)
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) : bindB img (codeAt site) = true := by
  have source : bindB Person.Program.Original.imgL (codeAt site) = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    cases site <;> decide +kernel
  rcases image with rfl | rfl
  · exact source
  · rw [bindB_eq] at source ⊢
    rw [bindF_congr (g := Person.Program.Original.imgL.fetch), source]
    intro k hk
    have unchanged : (List.range (codeAt site).words.size).all (fun k =>
      let p := (codeAt site).base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by
      cases site <;> decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ safe.1 safe.2).symm

private theorem at_small_offset (base : Word) {i j n : Nat}
    (hi : i < 1024) (hj : j < 1024) (width : n ≤ 64)
    (outside : i < j ∨ j + n ≤ i) :
    n ≤ (base + BitVec.ofNat 64 i - (base + BitVec.ofNat 64 j)).toNat := by
  have i' : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  have j' : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)]
  have same : base + BitVec.ofNat 64 i - (base + BitVec.ofNat 64 j) =
      BitVec.ofNat 64 i - BitVec.ofNat 64 j := by bv_omega
  rw [same]
  bv_omega

private theorem slots (sp : Word) (k : Nat) :
    resolverSlot (sp + 240) (BitVec.ofNat 64 k) = sp + BitVec.ofNat 64 (248 + 56*k) := by
  unfold resolverSlot
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, ← BitVec.add_assoc]
  have same : sp + 240 + 8 = sp + BitVec.ofNat 64 248 := by
    rw [BitVec.add_assoc]
    rfl
  rw [same]
  rfl

private theorem little_count (n : Nat) (bound : n < 5) :
    (evalRW .addw (BitVec.ofNat 64 (n+1)) 0).toNat = n+1 := by
  have indices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem readCounter (m : Mem) (sp : Word) (n : Nat) (bound : n < 5) :
    (loadVal .lwu (writeLE m (sp+528) (n+1) 4) (sp+528)).toNat = n+1 := by
  have read := readLE_writeLE_in m (sp+528) (n+1) (by decide : 0+4≤4) (by decide)
  have address : sp + 528 + BitVec.ofNat 64 0 = sp + 528 := BitVec.add_zero _
  rw [address] at read
  change (BitVec.ofNat 64 (readLE (writeLE m (sp+528) (n+1) 4) (sp+528) 4)).toNat = _
  rw [read]
  simp only [Nat.pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt (by omega : n+1 < 256^4), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n+1 < 2^64)]

/-- The exact two writes after insertion mark the new live resolver slot
as builtin Conv2D and increment the length. Older records are preserved. -/
theorem finish_insert_exact {site : AddSite} {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s mid t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (copy : CopiedAt site s.cpu.integer mid.cpu.integer)
    (live : mid.cpu.integer.exit = none) (link : aligned (mid.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom (stampDomain site) c.cpu.integer) mid t) :
    t.cpu.integer.pc = site.finishedPC ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) ∧
      loadVal .lw t.cpu.integer.mem (resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 n) + 40) =
        site.tag ∧
      ∀ k < n, let offset := resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 k) + 40
        loadVal .lw t.cpu.integer.mem offset = loadVal .lw s.cpu.integer.mem offset := by
  let sp := s.cpu.integer.reg 2
  let off := 248 + 56*n
  have near (i : Nat) (range : i < 4) :
      56 ≤ (sp + 528 + BitVec.ofNat 64 i - resolverSlot (sp+240) (s.cpu.integer.reg 10)).toNat := by
    rw [index, slots]
    change 56 ≤ (sp + BitVec.ofNat 64 528 + BitVec.ofNat 64 i - (sp + BitVec.ofNat 64 off)).toNat
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact at_small_offset sp (by omega) (by unfold off; omega) (by omega) (Or.inr (by unfold off; omega))
  have liveCount : loadVal .lwu mid.cpu.integer.mem (mid.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n := by
    rw [copy.sp, ← count]
    exact loadVal_congr .lwu (readLE_congr fun i hi => copy.frame _ (near i hi))
  have align : aligned site.stampPC 4 := by cases site <;> decide
  have rows : (List.range 7).all (alignedCodeRow (codeAt site)) = true := by cases site <;> decide +kernel
  have base := contiguous_aligned_process_run (n := 7) (bindStamp site image) align
    rows run (copy.pc.symm ▸ align)
  obtain ⟨pc, effect⟩ := stamp_replay copy.pc live link base
  have mem : t.cpu.integer.mem = writeLE (writeLE mid.cpu.integer.mem (sp + BitVec.ofNat 64 (off+40)) site.tag.toNat 4)
      (sp + 528) (n+1) 4 := by
    rw [effect]
    change writeLE (writeLE mid.cpu.integer.mem
        (mid.cpu.integer.reg 12 + mid.cpu.integer.reg 11 *
          loadVal .lwu mid.cpu.integer.mem (mid.cpu.integer.reg 2 + 528) + 40) site.tag.toNat 4)
      (mid.cpu.integer.reg 2 + 528)
      (evalRW .addw (loadVal .lwu mid.cpu.integer.mem (mid.cpu.integer.reg 2 + 528) + 1) 0).toNat 4 = _
    rw [liveCount, copy.stride, copy.tableBase, copy.sp]
    have add : BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n+1) := by
      rw [BitVec.ofNat_add]
      rfl
    rw [add, little_count n bound]
    unfold off sp
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul]
    simp only [BitVec.add_assoc]
    rfl
  have countAfter : (loadVal .lwu t.cpu.integer.mem (sp + 528)).toNat = n+1 :=
    (congrArg (fun m : Mem => (loadVal .lwu m (sp+528)).toNat) mem).trans (readCounter _ _ n bound)
  have stamped : loadVal .lw t.cpu.integer.mem (resolverSlot (sp + 240) (BitVec.ofNat 64 n) + 40) = site.tag := by
    let cell := sp + BitVec.ofNat 64 (off+40)
    have cellAt : resolverSlot (sp + 240) (BitVec.ofNat 64 n) + 40 = cell := by
      rw [slots]
      unfold cell
      change sp + BitVec.ofNat 64 off + BitVec.ofNat 64 40 = sp + BitVec.ofNat 64 (off+40)
      exact (BitVec.add_assoc _ _ _).trans (congrArg (fun x => sp + x) (BitVec.ofNat_add off 40).symm)
    rw [cellAt, mem]
    unfold NoCompiler.loadVal
    change (BitVec.ofNat 32 (readLE (writeLE (writeLE mid.cpu.integer.mem cell site.tag.toNat 4)
      (sp+528) (n+1) 4) cell 4)).signExtend 64 = _
    have separ (i : Nat) (hi : i < 4) :
        4 ≤ (cell + BitVec.ofNat 64 i - (sp+528)).toNat := by
      unfold cell
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact at_small_offset sp (i := off+40+i) (j := 528) (by unfold off; omega)
        (by decide) (by decide) (Or.inl (by unfold off; omega))
    rw [readLE_writeLE_out _ _ _ _ separ]
    have read := readLE_writeLE_in mid.cpu.integer.mem cell site.tag.toNat
      (by decide : 0+4≤4) (by decide)
    rw [show cell + BitVec.ofNat 64 0 = cell from BitVec.add_zero _] at read
    rw [read]
    cases site <;> decide
  have older (k : Nat) (earlier : k < n) :
      let addr := resolverSlot (sp+240) (BitVec.ofNat 64 k)
      ∀ j < 56, t.cpu.integer.mem (addr + BitVec.ofNat 64 j) =
        s.cpu.integer.mem (addr + BitVec.ofNat 64 j) := by
    intro addr j jBound
    have atSlot : addr = sp + BitVec.ofNat 64 (248+56*k) := slots _ _
    have untouched : t.cpu.integer.mem (addr + BitVec.ofNat 64 j) =
        mid.cpu.integer.mem (addr + BitVec.ofNat 64 j) := by
      rw [mem, atSlot, BitVec.add_assoc, ← BitVec.ofNat_add]
      have left : 248+56*k+j < 528 := by omega
      have right : 248+56*k+j < off+40 := by unfold off; omega
      have outer : 4 ≤ (sp + BitVec.ofNat 64 (248+56*k+j) - (sp+528)).toNat :=
        at_small_offset sp (i := 248+56*k+j) (j := 528) (by omega) (by decide) (by decide) (Or.inl left)
      rw [Machine.writeLE_other _ _ _ _ _ outer]
      exact Machine.writeLE_other _ _ _ _ _
        (at_small_offset sp (i := 248+56*k+j) (j := off+40)
          (by omega) (by unfold off; omega) (by decide) (Or.inl right))
    refine untouched.trans (copy.frame _ ?_)
    rw [index, slots, atSlot, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact at_small_offset sp (i := 248+56*k+j) (j := 248+56*n) (by omega) (by omega)
      (by decide) (Or.inl (by omega))
  have olderTag (k : Nat) (earlier : k < n) :
      let addr := resolverSlot (sp+240) (BitVec.ofNat 64 k) + 40
      loadVal .lw t.cpu.integer.mem addr = loadVal .lw s.cpu.integer.mem addr := by
    dsimp only
    apply loadVal_congr
    apply readLE_congr
    intro j jBound
    change j < 4 at jBound
    have same := older k earlier (40+j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
    exact same
  refine ⟨pc, countAfter, ?_, stamped, olderTag⟩
  unfold Lookup.registeredConv at previous ⊢
  rw [State.setReg_mem, State.reg_setReg_same _ _ _ (by decide)] at previous ⊢
  change (∀ k < (loadVal .lwu s.cpu.integer.mem (sp + 240 + 288)).toNat,
      _) at previous
  have countAt : sp + 240 + 288 = sp + 528 := by
    rw [BitVec.add_assoc]
    rfl
  rw [countAt, count] at previous
  rw [countAt, countAfter]
  have n' : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  rw [n'] at previous
  intro k belongs
  dsimp only
  intro opcode
  let atK := resolverSlot (sp+240) (BitVec.ofNat 64 k)
  have bounded : k ≤ n := by omega
  have atKrep : atK = sp + BitVec.ofNat 64 (248+56*k) := slots _ _
  have kept (j : Nat) (fit : j < 48)
      (skipStamp : 248 + 56*k + j < off+40) :
      t.cpu.integer.mem (atK + BitVec.ofNat 64 j) =
        mid.cpu.integer.mem (atK + BitVec.ofNat 64 j) := by
    rw [mem, atKrep, BitVec.add_assoc, ← BitVec.ofNat_add]
    have outer : 4 ≤ (sp + BitVec.ofNat 64 (248+56*k+j) - (sp+528)).toNat :=
      at_small_offset sp (i := 248+56*k+j) (j := 528) (by omega) (by decide) (by decide)
        (Or.inl (by omega))
    rw [Machine.writeLE_other _ _ _ _ _ outer]
    exact Machine.writeLE_other _ _ _ _ _
      (at_small_offset sp (i := 248+56*k+j) (j := off+40) (by omega)
        (by unfold off; omega) (by decide) (Or.inl skipStamp))
  by_cases last : k = n
  · subst k
    have tagConv : site.tag = 3 := stamped.symm.trans opcode
    have conv : site = .conv2d := by cases site <;> first | rfl | contradiction
    have saved : Registered mid.cpu.integer.mem atK := by
      unfold atK
      rw [← index]
      exact copy.registered conv
    exact registered_frame (after := t.cpu.integer.mem) saved (fun i hi => by
      have hit := kept (24+i) (by omega) (by unfold off; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hit
      exact hit)
  · have earlier : k < n := by omega
    have tag : loadVal .lw s.cpu.integer.mem (atK + 40) = 3 :=
      (olderTag k earlier).symm.trans opcode
    exact registered_frame (after := t.cpu.integer.mem) (previous k earlier tag) (fun i hi => by
      have same := older k earlier (24+i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
      exact same)

/-- The exact two writes after insertion mark the new live resolver slot
as builtin Conv2D and increment the length. Older records are preserved. -/
theorem finish_insert_at {site : AddSite} {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s mid t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (copy : CopiedAt site s.cpu.integer mid.cpu.integer)
    (live : mid.cpu.integer.exit = none) (link : aligned (mid.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom (stampDomain site) c.cpu.integer) mid t) :
    t.cpu.integer.pc = site.finishedPC ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) := by
  obtain ⟨next, length, kept, _, _⟩ := finish_insert_exact image copy live link bound index count previous run
  exact ⟨next, length, kept⟩

#print axioms finish_insert_exact

theorem finish_insert {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s mid t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (copy : Copied s.cpu.integer mid.cpu.integer)
    (live : mid.cpu.integer.exit = none) (link : aligned (mid.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) mid t) :
    t.cpu.integer.pc = 0x83788 ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) :=
  finish_insert_at (site := .conv2d) image copy live link bound index count previous run

#print axioms finish_insert_at

end Stamp

/-- The actual Conv2D registration preparation initializes the temporary
record while preserving the count, tags, and callbacks in the live table. -/
theorem prepare_conv_preserves_resolver {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x836a0) (live : s.cpu.integer.exit = none)
    (alignedSave : aligned (s.cpu.integer.reg 2 - 8) 8)
    (bounded : (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat ≤ 5)
    (registry : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => Person.Program.Dispatch.Process.ResolverConstructorPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x836ac ∧ t.cpu.integer.exit = none ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      Registered t.cpu.integer.mem (t.cpu.integer.reg 2) ∧
      loadVal .lwu t.cpu.integer.mem (t.cpu.integer.reg 2 + 528) =
        loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (t.cpu.integer.reg 2 + 240)) := by
  obtain ⟨done, alive, stack, known, frame⟩ :=
    Person.Program.Dispatch.Process.prepare_conv_registration image pc live alignedSave run
  let sp := s.cpu.integer.reg 2
  have keep (off : Nat) (low : 56 ≤ off) (high : off ≤ 532) :
      t.cpu.integer.mem (sp + BitVec.ofNat 64 off) =
        s.cpu.integer.mem (sp + BitVec.ofNat 64 off) := by
    apply frame
    · change 56 ≤ (sp + BitVec.ofNat 64 off - sp).toNat
      rw [BitVec.add_comm, BitVec.add_sub_cancel,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)]
      exact low
    · change 8 ≤ (sp + BitVec.ofNat 64 off - (sp - 8)).toNat
      have offset : sp + BitVec.ofNat 64 off - (sp - 8) = BitVec.ofNat 64 (off+8) := by
        rw [BitVec.ofNat_add]
        change sp + BitVec.ofNat 64 off - (sp - 8) = BitVec.ofNat 64 off + 8
        bv_omega
      rw [offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off+8 < 2^64)]
      omega
  have count (j : Nat) (hi : j < 4) :
      t.cpu.integer.mem (sp + 528 + BitVec.ofNat 64 j) =
        s.cpu.integer.mem (sp + 528 + BitVec.ofNat 64 j) := by
    have eq : sp + 528 + BitVec.ofNat 64 j = sp + BitVec.ofNat 64 (528+j) := by
      change sp + BitVec.ofNat 64 528 + BitVec.ofNat 64 j = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [eq]
    exact keep (528+j) (by omega) (by omega)
  have slot (k j : Nat) (hk : k < 5) (hj : j < 56) :
      t.cpu.integer.mem (resolverSlot (sp + 240) (BitVec.ofNat 64 k) + BitVec.ofNat 64 j) =
        s.cpu.integer.mem (resolverSlot (sp + 240) (BitVec.ofNat 64 k) + BitVec.ofNat 64 j) := by
    have atSlot : resolverSlot (sp + 240) (BitVec.ofNat 64 k) = sp + BitVec.ofNat 64 (248+56*k) := by
      unfold resolverSlot
      rw [BitVec.ofNat_add, BitVec.ofNat_mul]
      change sp + 240 + 8 + 56 * BitVec.ofNat 64 k = sp + (248 + 56 * BitVec.ofNat 64 k)
      bv_omega
    rw [atSlot, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (by omega) (by omega)
  have addr : s.cpu.integer.reg 2 + 240 + 288 = sp + 528 := by unfold sp; bv_omega
  refine ⟨done, alive, stack, stack.symm ▸ known, ?_, ?_⟩
  · rw [stack]
    exact loadVal_congr .lwu (readLE_congr count)
  · rw [stack]
    apply Lookup.registeredConv_transport registry
    · rw [State.reg_setReg_same _ _ _ (by decide), State.reg_setReg_same _ _ _ (by decide)]
    · simp only [State.setReg_mem, State.reg_setReg_same _ 10 _ (by decide), addr]
      exact count
    · simp only [State.setReg_mem, State.reg_setReg_same _ 10 _ (by decide), addr]
      intro k hk j hj
      have h := slot k (40+j) (by change k < (loadVal .lwu s.cpu.integer.mem
        (s.cpu.integer.reg 2 + 528)).toNat at hk; omega) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      exact h
    · simp only [State.setReg_mem, State.reg_setReg_same _ 10 _ (by decide), addr]
      intro k hk j hj
      have h := slot k (24+j) (by change k < (loadVal .lwu s.cpu.integer.mem
        (s.cpu.integer.reg 2 + 528)).toNat at hk; omega) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      exact h

#print axioms prepare_conv_preserves_resolver

end Person.Program.Dispatch.ResolverRegistration
