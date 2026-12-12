import Person.Program.Runtime.Allocator.Replay
import Person.Program.Runtime.Allocator.Cut

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
open NoCompiler.ISA.RV64.Mixed (Operation Width)
set_option maxRecDepth 100000

private abbrev headPC : Word := 0xc56c2

private def binReg : Reg := 15

private def writeLink (s : NoCompiler.ISA.RV64.Mixed.State) (offset : Word) (pc : Word) : NoCompiler.ISA.RV64.Mixed.State :=
  {s with integer := (s.integer.setMem
    (Machine.writeLE s.integer.mem (s.integer.reg binReg + offset) (s.integer.reg binReg).toNat 8)).setPc pc}

private def increment (s : NoCompiler.ISA.RV64.Mixed.State) : NoCompiler.ISA.RV64.Mixed.State :=
  {s with integer := (s.integer.setReg binReg (s.integer.reg binReg + 16)).setPc 0xc56c8}

/-- A closed-form update for one iteration of glibc's bin-list
initialization on the actual instruction range. -/
def binsIteration (s : NoCompiler.ISA.RV64.Mixed.State) (branchPC : Word) : NoCompiler.ISA.RV64.Mixed.State :=
  let a := writeLink s 24 0xc56c4
  let b := writeLink a 16 0xc56c6
  let c := increment b
  {c with integer := c.integer.setPc branchPC}

private theorem write_reg (s : NoCompiler.ISA.RV64.Mixed.State) (offset pc : Word) (r : Reg) :
    (writeLink s offset pc).integer.reg r = s.integer.reg r := by
  simp [writeLink, State.reg, State.setPc, State.setMem]

theorem binsIteration_counter (s : NoCompiler.ISA.RV64.Mixed.State) (branchPC : Word) :
    (binsIteration s branchPC).integer.pc = branchPC ∧
    (binsIteration s branchPC).integer.reg 15 = s.integer.reg 15 + 16 ∧
    (binsIteration s branchPC).integer.reg 14 = s.integer.reg 14 ∧
    (binsIteration s branchPC).integer.exit = s.integer.exit := by
  simp [binsIteration, increment, writeLink, binReg, State.setPc, State.setMem,
    State.setReg, State.reg, State.upd]

private def binsRaw (i : Fin 4) : Width × BitVec 32 :=
  match i.val with
  | 0 => (.compressed, 0xef9c)
  | 1 => (.compressed, 0xeb9c)
  | 2 => (.compressed, 0x07c1)
  | _ => (.ordinary, 0xfee79de3)

private def binsPC (i : Fin 4) : Word :=
  headPC + (BitVec.ofNat 64 (2 * i.val))

private def binsInstr (i : Fin 4) : Instr :=
  match i.val with
  | 0 => .store .sd 15 15 24
  | 1 => .store .sd 15 15 16
  | 2 => .iop .addi 15 15 16
  | _ => .branch .bne 15 14 (-6)

set_option maxRecDepth 100000 in
theorem bins_code_bound (candidate : Bool) (i : Fin 4) :
    (image candidate).fetch (binsPC i) = some (binsRaw i) ∧
    NoCompiler.ISA.RV64.Mixed.decodeFetched (binsRaw i) = some (.integer (binsInstr i)) := by
  rw [exact_fetch]
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have value := i.isLt
    have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases h with h | h | h | h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · exact .inr (.inr (.inr (Fin.ext h)))
  rcases choices with h | h | h | h <;> subst i <;> cases candidate <;> decide +kernel

private theorem binsStep {candidate : Bool} {os : NoCompiler.Deployment.Linux.LPSStartup.OS}
    {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS} {s t : NoCompiler.ISA.RV64.Mixed.State} (i : Fin 4)
    (pc : s.integer.pc = binsPC i) (live : s.integer.exit = none)
    (fetch : os.vm.canFetch (binsPC i) (binsRaw i).1)
    (access : InstrOk os.vm.perm (binsInstr i) s.integer)
    (effect : NoCompiler.ISA.RV64.Mixed.exec (binsRaw i).1 (.integer (binsInstr i)) s = some t) :
    Execution.step (machine startupModel (image candidate) pick) (.current ⟨s, os⟩) (.current ⟨t, os⟩) := by
  obtain ⟨raw, decoded⟩ := bins_code_bound candidate i
  rw [← pc] at raw fetch
  refine Execution.step.take (c := ⟨s, os⟩) (out := .next ⟨t, os⟩) live ?_
  exact Step.hardware raw fetch decoded (by intro _ h; cases h)
    (.exec raw decoded live access effect)

theorem bins_iteration_steps {candidate : Bool} {os : NoCompiler.Deployment.Linux.LPSStartup.OS}
    {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS} {s : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = headPC) (live : s.integer.exit = none)
    (fetch : ∀ i : Fin 4, os.vm.canFetch (binsPC i) (binsRaw i).1)
    (writes : ∀ off ∈ ([16, 24] : List Word), os.vm.perm.canWrite (s.integer.reg 15 + off) 8)
    (alignedLinks : ∀ off ∈ ([16, 24] : List Word), aligned (s.integer.reg 15 + off) 8) :
    let dst := if s.integer.reg 15 + 16 = s.integer.reg 14 then 0xc56cc else headPC
    Core.Steps (Execution.step (machine startupModel (image candidate) pick)) Execution.running
      (.current ⟨s, os⟩) (.current ⟨binsIteration s dst, os⟩) := by
  let a := writeLink s 24 0xc56c4
  let b := writeLink a 16 0xc56c6
  let c := increment b
  have step0 : Execution.step (machine startupModel (image candidate) pick)
      (.current ⟨s, os⟩) (.current ⟨a, os⟩) := by
    apply binsStep 0 pc live (fetch 0)
    · exact writes 24 (by simp)
    · have h := alignedLinks 24 (by simp)
      simp [a, writeLink, binReg, binsRaw, binsInstr, NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger,
        NoCompiler.exec, ea, State.setPc, pc, NoCompiler.ISA.RV64.Mixed.Width.bytes, StOp.width] <;> exact h
  have step1 : Execution.step (machine startupModel (image candidate) pick)
      (.current ⟨a, os⟩) (.current ⟨b, os⟩) := by
    apply binsStep (s := a) 1 rfl live (fetch 1)
    · change os.vm.perm.canWrite (a.integer.reg 15 + 16) 8
      rw [show a.integer.reg 15 = s.integer.reg 15 from write_reg _ _ _ _]
      exact writes 16 (by simp)
    · have h : aligned (a.integer.reg 15 + 16) 8 := by
        rw [show a.integer.reg 15 = s.integer.reg 15 from write_reg _ _ _ _]
        exact alignedLinks 16 (by simp)
      simp [b, writeLink, binReg, binsRaw, binsInstr, NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger,
        NoCompiler.exec, ea, State.setPc, show a.integer.pc = 0xc56c4 from rfl,
        NoCompiler.ISA.RV64.Mixed.Width.bytes, StOp.width] <;> exact h
  have step2 : Execution.step (machine startupModel (image candidate) pick)
      (.current ⟨b, os⟩) (.current ⟨c, os⟩) := by
    apply binsStep (s := b) 2 rfl live (fetch 2) trivial
    simp [c, increment, binReg, binsRaw, binsInstr, NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger,
      NoCompiler.exec, evalI, State.setPc, show b.integer.pc = 0xc56c6 from rfl, NoCompiler.ISA.RV64.Mixed.Width.bytes]
  have cLive : c.integer.exit = none := by
    simpa [c, increment, b, a, writeLink, State.setReg, State.setPc, State.setMem, binReg] using live
  refine .step live step0 (.step live step1 (.step live step2 (.step cLive ?_ (.refl _))))
  apply binsStep 3 rfl cLive (fetch 3) trivial
  have count : c.integer.reg 15 = s.integer.reg 15 + 16 :=
    (binsIteration_counter s 0).2.1
  have last : c.integer.reg 14 = s.integer.reg 14 := (binsIteration_counter s 0).2.2.1
  have cPC : c.integer.pc = 0xc56c8 := rfl
  have back : c.integer.pc + (-6 : Word) = headPC := by rw [cPC]; rfl
  have advance : c.integer.pc + 4 = 0xc56cc := by rw [cPC]; rfl
  have alignHead : aligned headPC 2 := by decide
  have branch : evalBr .bne (c.integer.reg 15) (c.integer.reg 14) =
      (s.integer.reg 15 + 16 != s.integer.reg 14) := by simp [evalBr, count, last]
  unfold binsRaw binsInstr
  change ((NoCompiler.ISA.RV64.Mixed.execInteger .ordinary (.branch .bne 15 14 (-6)) c.integer).map
      (fun t => {c with integer := t})) = _
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, branch, bne_iff_ne, NoCompiler.ISA.RV64.Mixed.Width.bytes, advance]
  have sign : BitVec.signExtend 64 (-6 : BitVec 13) = (-6 : Word) := by decide
  rw [sign, back, ite_eq_left alignHead]
  simp [binsIteration, c, b, a]
  split <;> rfl

/-- Iterate the audited update, taking the final fallthrough only at the
end of the batch. The memory writes remain part of the resulting state. -/
def binsBatch : Nat → NoCompiler.ISA.RV64.Mixed.State → NoCompiler.ISA.RV64.Mixed.State
  | 0, s => s
  | 1, s => binsIteration s 0xc56cc
  | n + 2, s => binsBatch (n + 1) (binsIteration s headPC)

theorem bins_batch_steps {candidate : Bool} {os : NoCompiler.Deployment.Linux.LPSStartup.OS}
    {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS} {s : NoCompiler.ISA.RV64.Mixed.State} {first : Nat} (n : Nat)
    (bound : first + n ≤ 127)
    (pc : s.integer.pc = headPC) (live : s.integer.exit = none)
    (iter : s.integer.reg 15 = BitVec.ofNat 64 (0xe3b00 + 16 * first))
    (last : s.integer.reg 14 = BitVec.ofNat 64 (0xe3b00 + 16 * (first + n)))
    (fetch : ∀ i : Fin 4, os.vm.canFetch (binsPC i) (binsRaw i).1)
    (writes : ∀ k < 127, ∀ off ∈ ([16, 24] : List Word),
      os.vm.perm.canWrite (BitVec.ofNat 64 (0xe3b00 + 16 * k) + off) 8)
    (alignedLinks : ∀ k < 127, ∀ off ∈ ([16, 24] : List Word),
      aligned (BitVec.ofNat 64 (0xe3b00 + 16 * k) + off) 8) :
    Core.Steps (Execution.step (machine startupModel (image candidate) pick)) Execution.running
      (.current ⟨s, os⟩) (.current ⟨binsBatch n s, os⟩) := by
  induction n generalizing first s with
  | zero => exact .refl _
  | succ n ih =>
    have inside : first < 127 := by omega
    have next : s.integer.reg 15 + 16 = BitVec.ofNat 64 (0xe3b00 + 16 * (first + 1)) := by
      rw [iter]
      change BitVec.ofNat 64 _ + BitVec.ofNat 64 16 = _
      rw [← BitVec.ofNat_add]
      congr 1
    have one := bins_iteration_steps (candidate := candidate) (pick := pick)
      pc live fetch (iter.symm ▸ writes first inside) (iter.symm ▸ alignedLinks first inside)
    cases n with
    | zero =>
      have done : s.integer.reg 15 + 16 = s.integer.reg 14 := next.trans last.symm
      simpa only [binsBatch, ite_eq_left done] using one
    | succ m =>
      have more : s.integer.reg 15 + 16 ≠ s.integer.reg 14 := by
        rw [next, last]
        intro same
        have this := congrArg BitVec.toNat same
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      simp only [ite_eq_right more] at one
      obtain ⟨atHead, index, endReg, active⟩ := binsIteration_counter s headPC
      refine one.trans (ih (first := first + 1) (by omega) atHead (active.trans live)
        (index.trans next) ?_)
      rw [endReg, last]
      congr 1
      omega

private theorem allocator_bins_fetch (candidate : Bool) (i : Fin 4) :
    (allocatorOS candidate).vm.canFetch (binsPC i) (binsRaw i).1 := by
  change (initial candidate).os.vm.canFetch (binsPC i) (binsRaw i).1
  apply executable (candidate := candidate)
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
    rcases h with h | h | h | h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · exact .inr (.inr (.inr (Fin.ext h)))
  rcases choices with q | q | q | q <;> subst i <;> decide

private theorem allocator_bins_address (k : Nat) (inside : k < 127) {off : Word}
    (offset : off ∈ ([16, 24] : List Word)) :
    let addr := BitVec.ofNat 64 (0xe3b00 + 16 * k) + off
    aligned addr 8 ∧ (⟨0xe3000, 0x2a000⟩ : Region).covers addr 8 := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at offset
  rcases offset with rfl | rfl <;>
    simp only [aligned, Machine.Region.covers, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_sub, show (16 : Word).toNat = 16 by rfl,
      show (24 : Word).toNat = 24 by rfl, show (0xe3000 : Word).toNat = 0xe3000 by rfl] <;> omega

set_option maxRecDepth 100000 in
theorem actual_bins_batch {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s : NoCompiler.ISA.RV64.Mixed.State} (atLoop : binsWalk candidate = some s)
    (pc : s.integer.pc = binsLoopPC) (live : s.integer.exit = none) :
    Core.Steps (Execution.step (machine startupModel (image candidate) pick)) Execution.running
      (.current ⟨s, allocatorOS candidate⟩) (.current ⟨binsBatch 127 s, allocatorOS candidate⟩) := by
  obtain ⟨u, found, state⟩ := bins_profile candidate
  have eq := Option.some.inj (atLoop.symm.trans found)
  subst u
  have counter : s.integer.reg 15 = BitVec.ofNat 64 (0xe3b00 + 16 * 0) := congrArg Prod.fst state
  have finish : s.integer.reg 14 = BitVec.ofNat 64 (0xe3b00 + 16 * (0 + 127)) := congrArg Prod.snd state
  have writable : (⟨0xe3000, 0x2a000⟩ : Region) ∈ (allocatorOS candidate).vm.perm.wr := by
    cases candidate <;> decide +kernel
  refine bins_batch_steps (first := 0) 127 (by decide) pc live counter finish
    (allocator_bins_fetch candidate) ?_ ?_
  · intro k hk off ho
    exact Machine.Perm.canWrite_of_covers writable (allocator_bins_address k hk ho).2
  · intro k hk off ho
    exact (allocator_bins_address k hk ho).1

/-- Compose the entry replay with the inductive loop proof. This avoids
kernel reduction across all 508 individual loop instructions. -/
theorem replay_through_bins {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {r : NoCompiler.ISA.RV64.Mixed.State} (random : randomWalk candidate = some r) :
    ∃ s, binsWalk candidate = some s ∧
      let os := allocatorOS candidate
      let post := returnState r.integer (NoCompiler.Deployment.Linux.Readlink.output (r.integer.reg 10) allocatorSeed) []
      Core.Steps (Execution.step (machine startupModel (image candidate) pick)) Execution.running
        (.current ⟨{r with integer := post}, os⟩) (.current ⟨binsBatch 127 s, os⟩) := by
  obtain ⟨s, found, _⟩ := bins_profile candidate
  have checked := found
  rw [binsWalk, random] at checked
  obtain ⟨before, ⟨_, _, stop⟩, live⟩ :=
    allocator_walk_until_sound (candidate := candidate) (pick := pick)
      (stopAt := fun pc _ => pc == binsLoopPC) 64 checked
  have pc : s.integer.pc = binsLoopPC := beq_iff_eq.mp stop
  exact ⟨s, found, before.trans (actual_bins_batch found pc live)⟩

#print axioms replay_through_bins
#print axioms actual_bins_batch
#print axioms bins_batch_steps
#print axioms bins_iteration_steps
#print axioms bins_code_bound
#print axioms binsIteration_counter

end Person.Program.Linux.TLSBoot
