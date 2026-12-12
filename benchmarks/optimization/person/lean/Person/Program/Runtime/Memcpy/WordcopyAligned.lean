import Person.Program.Runtime.Memcpy.WordcopyBlocks
open NoCompiler.ISA.RV64.Rel

/-! # libc's aligned forward word-copy helper

The aligned helper from its ELF entry through the jump table, the residue bursts, the full bursts
and the last store (`aligned_wordcopy_frame`), over the blocks of
`Person.Program.Runtime.Memcpy.WordcopyBlocks`. -/

namespace Person.Program.Runtime.Memcpy
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open NoCompiler.ISA.RV64.Rel.MixedBlock
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

open Person.Program.Tensor.EvalFrame (isMemcpyPC isMemcpyPC_sound MemcpyPC memcpy_process_run)

private theorem alignedSupported (s : NoCompiler.ISA.RV64.Mixed.State) (inside : AlignedBody s) : MemcpyPC s.integer.pc := by
  have a : (alignedBurst.map Row.pc).all isMemcpyPC = true := by decide +kernel
  have b : (alignedCarry.map Row.pc).all isMemcpyPC = true := by decide +kernel
  rcases inside with burst | branch | carry | jump
  · exact isMemcpyPC_sound (List.all_eq_true.mp a _ burst)
  · rw [branch]
    exact isMemcpyPC_sound (by decide +kernel)
  · exact isMemcpyPC_sound (List.all_eq_true.mp b _ carry)
  · rw [jump]
    exact isMemcpyPC_sound (by decide +kernel)

theorem unalignedSupported (s : NoCompiler.ISA.RV64.Mixed.State) (inside : UnalignedBody s) :
    MemcpyPC s.integer.pc := by
  have a : (unalignedBurst.map Row.pc).all isMemcpyPC = true := by decide +kernel
  rcases inside with body | finish
  · exact isMemcpyPC_sound (List.all_eq_true.mp a _ body)
  · rw [finish]
    exact isMemcpyPC_sound (by decide +kernel)

theorem aligned_process_body_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0xcaa08) (live : s.cpu.integer.exit = none)
    (cursor : s.cpu.integer.reg 10 = s.cpu.integer.reg 15 + 16)
    (remaining : s.cpu.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (multiple : 8 ∣ n) (within : 8 * n < 2 ^ 64)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => AlignedBody c.cpu) s t) :
    t.cpu.integer.pc = 0xcaa64 ∧
    t.cpu.integer.reg 10 = s.cpu.integer.reg 10 + BitVec.ofNat 64 (8*n - 16) ∧
    t.cpu.integer.reg 12 = 0 ∧
    ∀ x, 8*n - 16 ≤ (x - s.cpu.integer.reg 10).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x :=
  aligned_body_frame image entry live cursor remaining positive multiple within
    (memcpy_process_run image alignedSupported run)

theorem unaligned_process_body_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0xcab26) (live : s.cpu.integer.exit = none)
    (cursor : s.cpu.integer.reg 10 = s.cpu.integer.reg 11)
    (remaining : s.cpu.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (multiple : 4 ∣ n) (within : 8 * n < 2 ^ 64)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => UnalignedBody c.cpu) s t) :
    t.cpu.integer.pc = 0xcab8c ∧
    t.cpu.integer.reg 10 = s.cpu.integer.reg 10 + BitVec.ofNat 64 (8*n) ∧
    t.cpu.integer.reg 12 = 0 ∧
    ∀ x, 8*n ≤ (x - s.cpu.integer.reg 10).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x :=
  unaligned_body_frame image entry live cursor remaining positive multiple within
    (memcpy_process_run image unalignedSupported run)

theorem ended_run {σ : Type} {step : σ → σ → Prop} {D : σ → Prop} {s t : σ}
    (run : Core.Run step D s t) (outside : ¬ D s) : t = s :=
  (Core.Run.toN run).choose_spec.final outside

/-- Resume the aligned loop after the residue burst or the last full burst.
With no full words left, control goes immediately to the pending store. -/
theorem aligned_after_branch {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {n : Nat} (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa4c) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 15)
    (remaining : s.integer.reg 12 = BitVec.ofNat 64 n)
    (multiple : 8 ∣ n) (within : 8*n < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) AlignedBody s t) :
    t.integer.pc = 0xcaa64 ∧ t.integer.reg 10 = s.integer.reg 10 + BitVec.ofNat 64 (8*n) ∧
    t.integer.reg 12 = 0 ∧
    ∀ x, 8*n ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  obtain ⟨v, step, tail⟩ := take_region_step run (Or.inr (Or.inl entry))
  have branch := branch_step (raw := (.compressed, 0x0000ce01)) (op := .beq) (r := 12)
    (q := 0) (off := 24) image entry (by decide +kernel) (by decide) (by decide) step
  by_cases empty : n = 0
  · have vPc : v.integer.pc = 0xcaa64 := by rw [branch, remaining, empty]; rfl
    have atEnd := ended_run tail (show ¬ AlignedBody v by unfold AlignedBody; rw [vPc]; decide +kernel)
    subst t
    rw [empty] at remaining ⊢
    constructor
    · exact vPc
    · rw [branch]
      exact ⟨by change s.integer.reg 10 = s.integer.reg 10 + 0; bv_omega,
        by rw [State.setPc_reg]; exact remaining, fun _ _ => rfl⟩
  · have positive : 0 < n := by omega
    have wn : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have nz : s.integer.reg 12 ≠ 0 := by
      rw [remaining]
      intro e
      rw [e] at wn
      change 0 = n at wn
      omega
    have vPc : v.integer.pc = 0xcaa4e := by
      rw [branch]
      simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nz,
        Bool.false_eq_true, ite_false]
      rfl
    have check : checked img.fetch 0xcaa62 alignedCarry = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨w, wPc, block, carried⟩ := replay_region check vPc (by decide +kernel)
      (fun _ h => .inr (.inr (.inl h))) tail
    have v10 : v.integer.reg 10 = s.integer.reg 10 := by rw [branch, State.setPc_reg]
    obtain ⟨w10, w15, w12, wLive, frame⟩ := aligned_carry image vPc
      (by rw [branch, State.setPc_exit]; exact live)
      (by simp only [branch, State.setPc_reg, cursor]) block
    obtain ⟨y, backedge, loop⟩ := take_region_step carried (Or.inr (Or.inr (Or.inr wPc)))
    have jump := aligned_backedge image wPc backedge
    have yCursor : y.integer.reg 10 = y.integer.reg 15 + 16 := by
      simp only [jump, State.setPc_reg, w10, w15]
    have yCount : y.integer.reg 12 = BitVec.ofNat 64 n := by
      rw [jump, State.setPc_reg, w12, branch, State.setPc_reg, remaining]
    have y10 : y.integer.reg 10 = s.integer.reg 10 + 16 := by rw [jump, State.setPc_reg, w10, v10]
    obtain ⟨atFinal, next, count, frameLoop⟩ := aligned_body_frame image
      (by rw [jump]; rfl) (by rw [jump, State.setPc_exit]; exact wLive)
      yCursor yCount positive multiple within loop
    have lower : 8 ≤ n := Nat.le_of_dvd positive multiple
    refine ⟨atFinal, ?_, count, ?_⟩
    · have split : 8*n = 16 + (8*n - 16) := by omega
      rw [next, y10, split, BitVec.ofNat_add]
      bv_omega
    · intro x untouched
      have outside : 8*n - 16 ≤ (x - y.integer.reg 10).toNat := by
        rw [y10]
        exact limitWord (index := 16) (by omega) (by omega) untouched
      have firstOutside : 16 ≤ (x - v.integer.reg 10).toNat := by rw [v10]; omega
      rw [frameLoop x outside, jump, State.setPc_mem, frame x firstOutside, branch, State.setPc_mem]

theorem unaligned_after_branch {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {n : Nat} (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcab8a) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 11)
    (remaining : s.integer.reg 12 = BitVec.ofNat 64 n)
    (multiple : 4 ∣ n) (within : 8*n < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) UnalignedBody s t) :
    t.integer.pc = 0xcab8c ∧ t.integer.reg 10 = s.integer.reg 10 + BitVec.ofNat 64 (8*n) ∧
    t.integer.reg 12 = 0 ∧
    ∀ x, 8*n ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  obtain ⟨v, step, tail⟩ := take_region_step run (Or.inr entry)
  have branch := branch_step (raw := (.compressed, 0x0000fe51)) (op := .bne) (r := 12)
    (q := 0) (off := -100) image entry (by decide +kernel) (by decide) (by decide) step
  by_cases empty : n = 0
  · have vPc : v.integer.pc = 0xcab8c := by rw [branch, remaining, empty]; rfl
    have atEnd := ended_run tail (show ¬ UnalignedBody v by unfold UnalignedBody; rw [vPc]; decide +kernel)
    subst t
    rw [empty] at remaining ⊢
    constructor
    · exact vPc
    · rw [branch]
      exact ⟨by change s.integer.reg 10 = s.integer.reg 10 + 0; bv_omega,
        by rw [State.setPc_reg]; exact remaining, fun _ _ => rfl⟩
  · have wn : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have nz : s.integer.reg 12 ≠ 0 := by
      rw [remaining]
      intro e
      rw [e] at wn
      change 0 = n at wn
      omega
    have vPc : v.integer.pc = 0xcab26 := by
      rw [branch]
      simp only [State.setPc, evalBr, State.reg_zero, bne_iff_ne.mpr nz, ite_true]
      rfl
    have output := unaligned_body_frame image vPc
      (by rw [branch, State.setPc_exit]; exact live)
      (by simp only [branch, State.setPc_reg, cursor])
      (by rw [branch, State.setPc_reg, remaining]) (by omega) multiple within tail
    simpa only [branch, State.setPc_mem, State.setPc_reg] using output

theorem split_run {σ : Type} {step : σ → σ → Prop} {D E : σ → Prop}
    {s t : σ} (subset : ∀ u, D u → E u) (run : Core.Run step E s t) :
    ∃ u, Core.Run step D s u ∧ Core.Run step E u t := by
  induction run with
  | @done u notE => exact ⟨u, .done (fun h => notE (subset u h)), .done notE⟩
  | @step u v _ active one rest ih =>
    by_cases localPc : D u
    · obtain ⟨w, segment, later⟩ := ih
      exact ⟨w, .step localPc one segment, later⟩
    · exact ⟨u, .done localPc, .step active one rest⟩

private theorem combineCopy {s u v t : State} {begin : Word} {a b : Nat}
    (uCursor : u.reg 10 = begin + BitVec.ofNat 64 a)
    (vCursor : v.reg 10 = u.reg 10 + BitVec.ofNat 64 b)
    (firstFrame : ∀ x, a ≤ (x - begin).toNat → u.mem x = s.mem x)
    (secondFrame : ∀ x, b ≤ (x - u.reg 10).toNat → v.mem x = u.mem x)
    (lastFrame : ∀ x, 8 ≤ (x - v.reg 10).toNat → t.mem x = v.mem x)
    (finite : a + b + 8 < 2 ^ 64) (x : Word) (away : a + b + 8 ≤ (x - begin).toNat) :
    t.mem x = s.mem x := by
  have cut1 : b ≤ (x - u.reg 10).toNat := by
    rw [uCursor]
    exact limitWord (index := a) (by omega) finite away
  have cut2 : 8 ≤ (x - v.reg 10).toNat := by
    rw [vCursor, uCursor, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact limitWord (index := a + b) (by omega) finite away
  exact (lastFrame x cut2).trans ((secondFrame x cut1).trans (firstFrame x (by omega)))

private theorem alignedShape {shape : BurstSpan} (h : shape ∈ alignedResidues) :
    shape.stop = 0xcaa4c ∧ shape.baseReg = 15 ∧ shape.finish = 64 ∧ shape.decrement = 8 ∧
      shape.start ≤ 56 ∧ shape.rows ⊆ alignedBurst := by
  obtain ⟨⟨pc, reg, offset⟩, listed, rfl⟩ := List.mem_map.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  refine ⟨rfl, rfl, rfl, rfl, ?_, List.dropWhile_subset _⟩
  rcases listed with h | h | h | h | h | h <;> cases h <;> decide

private theorem unalignedShape {shape : BurstSpan} (h : shape ∈ unalignedResidues) :
    shape.stop = 0xcab8a ∧ shape.baseReg = 11 ∧ shape.finish = 32 ∧ shape.decrement = 4 ∧
      shape.start ≤ 24 ∧ shape.rows ⊆ unalignedBurst := by
  obtain ⟨⟨pc, reg, offset⟩, listed, rfl⟩ := List.mem_map.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  refine ⟨rfl, rfl, rfl, rfl, ?_, List.dropWhile_subset _⟩
  rcases listed with h | h | h | h <;> cases h <;> decide

private theorem residueBind {shape : BurstSpan} {img : NoCompiler.ISA.RV64.Mixed.Image}
    (site : shape ∈ alignedResidues ++ unalignedResidues)
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) :
    checked img.fetch shape.stop shape.rows = true ∧ shape.stop ∉ shape.rows.map Row.pc := by
  have h := List.all_eq_true.mp residuesChecked shape site
  simp only [residueChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨checks_both image h.1.1.1 h.1.1.2, h.2.1⟩

abbrev WithLast (body : NoCompiler.ISA.RV64.Mixed.State → Prop) (rows : List Row) (s : NoCompiler.ISA.RV64.Mixed.State) :=
  body s ∨ s.integer.pc ∈ rows.map Row.pc

theorem live_at_start {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {D : NoCompiler.ISA.RV64.Mixed.State → Prop}
    {s t : NoCompiler.ISA.RV64.Mixed.State} (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) D s t) (inside : D s) :
    s.integer.exit = none := by
  obtain ⟨_, step, _⟩ := take_region_step run inside
  cases step with
  | exec _ _ live _ _ => exact live

/-- Any aligned residue burst, subsequent full bursts, and the pending
last store. The remaining count measures full words after the residual
burst, which is a multiple of eight. -/
theorem aligned_residue_complete {shape : BurstSpan} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {remaining : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (site : shape ∈ alignedResidues) (pc : s.integer.pc = first shape.rows shape.stop)
    (live : s.integer.exit = none)
    (cursor : s.integer.reg shape.firstReg =
      s.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start)
    (count : s.integer.reg 12 = BitVec.ofNat 64 (remaining + 8))
    (groups : 8 ∣ remaining) (finite : shape.finish - shape.start + 8*remaining + 8 < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (WithLast AlignedBody alignedLast) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x,
      shape.finish - shape.start + 8*remaining + 8 ≤ (x - s.integer.reg shape.firstReg).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨hstop, baseReg, finish, decrement, start, subset⟩ := alignedShape site
  have member := List.mem_append_left unalignedResidues site
  obtain ⟨boundCheck, exit⟩ := residueBind member image
  have covers (u : NoCompiler.ISA.RV64.Mixed.State) (h : u.integer.pc ∈ shape.rows.map Row.pc) :
      WithLast AlignedBody alignedLast u := by
    obtain ⟨row, rowIn, eq⟩ := List.mem_map.mp h
    exact .inl (.inl (List.mem_map.mpr ⟨row, subset rowIn, eq⟩))
  obtain ⟨u, uPc, residueRun, next⟩ := replay_region boundCheck pc exit covers run
  obtain ⟨u10, uBase, uCount, uLive, firstFrame⟩ := residue_frame member image pc live cursor residueRun
  have u15 : u.integer.reg 10 = u.integer.reg 15 := by rw [← baseReg]; exact uBase.symm
  have remaining' : u.integer.reg 12 = BitVec.ofNat 64 remaining := by
    rw [uCount, count, decrement, BitVec.ofNat_add]
    bv_omega
  obtain ⟨v, burstRun, pending⟩ := split_run (D := AlignedBody) (fun _ => Or.inl) next
  obtain ⟨vPc, v0, _, loopFrame⟩ := aligned_after_branch image (uPc.trans hstop) uLive u15
    remaining' groups (by omega) burstRun
  have checkedLast : checked img.fetch 0xcaa66 alignedLast = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨w, wPc, finalRun, endRun⟩ := replay_region checkedLast vPc (by decide +kernel)
    (fun _ => Or.inr) pending
  have last := ended_run endRun (show ¬ WithLast AlignedBody alignedLast w by
    unfold WithLast AlignedBody
    rw [wPc]
    decide +kernel)
  have liveV : v.integer.exit = none := live_at_start finalRun (by rw [vPc]; decide +kernel)
  obtain ⟨_, _, _, lastFrame⟩ := last_word_frame (rows := alignedLast) (stop := 0xcaa66)
    (by unfold lastWordSites; simp) image vPc liveV finalRun
  rw [last]
  refine ⟨wPc, ?_⟩
  intro x outside
  have nextDst : u.integer.reg 10 = s.integer.reg shape.firstReg +
      BitVec.ofNat 64 (shape.finish - shape.start) := by
    have full : shape.finish = shape.start + (shape.finish - shape.start) := by omega
    rw [u10, cursor, BitVec.add_assoc, ← BitVec.ofNat_add, ← full]
  exact combineCopy nextDst v0 firstFrame loopFrame lastFrame finite x outside

/-- The corresponding residue-through-last-store boundary for the
unaligned-source helper. Its full bursts contain four words. -/
theorem unaligned_residue_complete {shape : BurstSpan} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {remaining : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (site : shape ∈ unalignedResidues) (pc : s.integer.pc = first shape.rows shape.stop)
    (live : s.integer.exit = none)
    (cursor : s.integer.reg shape.firstReg =
      s.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start)
    (count : s.integer.reg 12 = BitVec.ofNat 64 (remaining + 4))
    (groups : 4 ∣ remaining) (finite : shape.finish - shape.start + 8*remaining + 8 < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (WithLast UnalignedBody unalignedLast) s t) :
    t.integer.pc = 0xcab98 ∧ ∀ x,
      shape.finish - shape.start + 8*remaining + 8 ≤ (x - s.integer.reg shape.firstReg).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨hstop, baseReg, finish, decrement, start, subset⟩ := unalignedShape site
  have member := List.mem_append_right alignedResidues site
  obtain ⟨boundCheck, exit⟩ := residueBind member image
  have covers (u : NoCompiler.ISA.RV64.Mixed.State) (h : u.integer.pc ∈ shape.rows.map Row.pc) :
      WithLast UnalignedBody unalignedLast u := by
    obtain ⟨row, rowIn, eq⟩ := List.mem_map.mp h
    exact .inl (.inl (List.mem_map.mpr ⟨row, subset rowIn, eq⟩))
  obtain ⟨u, uPc, residueRun, next⟩ := replay_region boundCheck pc exit covers run
  obtain ⟨u10, uBase, uCount, uLive, firstFrame⟩ := residue_frame member image pc live cursor residueRun
  have u11 : u.integer.reg 10 = u.integer.reg 11 := by rw [← baseReg]; exact uBase.symm
  have remaining' : u.integer.reg 12 = BitVec.ofNat 64 remaining := by
    rw [uCount, count, decrement, BitVec.ofNat_add]
    bv_omega
  obtain ⟨v, burstRun, pending⟩ := split_run (D := UnalignedBody) (fun _ => Or.inl) next
  obtain ⟨vPc, v0, _, loopFrame⟩ := unaligned_after_branch image (uPc.trans hstop) uLive u11
    remaining' groups (by omega) burstRun
  have checkedLast : checked img.fetch 0xcab98 unalignedLast = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨w, wPc, finalRun, endRun⟩ := replay_region checkedLast vPc (by decide +kernel)
    (fun _ => Or.inr) pending
  have last := ended_run endRun (show ¬ WithLast UnalignedBody unalignedLast w by
    unfold WithLast UnalignedBody
    rw [wPc]
    decide +kernel)
  have liveV : v.integer.exit = none := live_at_start finalRun (by rw [vPc]; decide +kernel)
  obtain ⟨_, _, _, lastFrame⟩ := last_word_frame (rows := unalignedLast) (stop := 0xcab98)
    (by unfold lastWordSites; simp) image vPc liveV finalRun
  rw [last]
  refine ⟨wPc, ?_⟩
  intro x outside
  have nextDst : u.integer.reg 10 = s.integer.reg shape.firstReg +
      BitVec.ofNat 64 (shape.finish - shape.start) := by
    have full : shape.finish = shape.start + (shape.finish - shape.start) := by omega
    rw [u10, cursor, BitVec.add_assoc, ← BitVec.ofNat_add, ← full]
  exact combineCopy nextDst v0 firstFrame loopFrame lastFrame finite x outside

structure AlignedEntry where
  residue : Nat
  rows : List Row
  stop : Word
  target : Word
  jumpWord : Option (BitVec 32)
  burst : BurstSpan

instance : Inhabited BurstSpan :=
  ⟨⟨[], 0, 0, 0, 0, 0, 0⟩⟩

def alignedEntries : List AlignedEntry :=
  [
   ⟨2, [⟨0xcaa74, (.ordinary, 0x0005b803)⟩, ⟨0xcaa78, (.compressed, 0x000086aa)⟩, ⟨0xcaa7a, (.ordinary, 0xfd058593)⟩, ⟨0xcaa7e, (.ordinary, 0xfc850793)⟩, ⟨0xcaa82, (.compressed, 0x00000619)⟩], 0xcaa84, 0xcaa3a, some 0xbf5d, (alignedResidues[5]!)⟩,
   ⟨3, [⟨0xcaa86, (.compressed, 0x00006198)⟩, ⟨0xcaa88, (.ordinary, 0xfd050793)⟩, ⟨0xcaa8c, (.ordinary, 0xfd858593)⟩, ⟨0xcaa90, (.compressed, 0x00000615)⟩], 0xcaa92, 0xcaa30, some 0xbf79, (alignedResidues[4]!)⟩,
   ⟨4, [⟨0xcaa94, (.ordinary, 0x0005b803)⟩, ⟨0xcaa98, (.compressed, 0x000086aa)⟩, ⟨0xcaa9a, (.compressed, 0x00001581)⟩, ⟨0xcaa9c, (.ordinary, 0xfd850793)⟩, ⟨0xcaaa0, (.compressed, 0x00000611)⟩], 0xcaaa2, 0xcaa26, some 0xb751, (alignedResidues[3]!)⟩,
   ⟨5, [⟨0xcaaa4, (.compressed, 0x00006198)⟩, ⟨0xcaaa6, (.ordinary, 0xfe050793)⟩, ⟨0xcaaaa, (.compressed, 0x000015a1)⟩, ⟨0xcaaac, (.compressed, 0x0000060d)⟩], 0xcaaae, 0xcaa1c, some 0xb7bd, (alignedResidues[2]!)⟩,
   ⟨6, [⟨0xcaab0, (.ordinary, 0x0005b803)⟩, ⟨0xcaab4, (.compressed, 0x000086aa)⟩, ⟨0xcaab6, (.compressed, 0x000015c1)⟩, ⟨0xcaab8, (.ordinary, 0xfe850793)⟩, ⟨0xcaabc, (.compressed, 0x00000609)⟩], 0xcaabe, 0xcaa12, some 0xbf91, (alignedResidues[1]!)⟩,
   ⟨7, [⟨0xca9fe, (.compressed, 0x00006198)⟩, ⟨0xcaa00, (.ordinary, 0xff050793)⟩, ⟨0xcaa04, (.compressed, 0x000015e1)⟩, ⟨0xcaa06, (.compressed, 0x00000605)⟩], 0xcaa08, 0xcaa08, none, (alignedResidues[0]!)⟩
  ]

private def entryPost (route : AlignedEntry) (σ : Side) : Bool :=
  Gen.get σ route.burst.firstReg.val == .var 10 &&
    Gen.get σ 15 == plus 10 (-BitVec.ofNat 64 route.burst.start) &&
    Gen.get σ 12 == plus 12 (BitVec.ofNat 64 (8 - route.residue)) &&
    σ.mem == .mvar 0

private noncomputable def entryJumpCheck (route : AlignedEntry) : Bool :=
  match route.jumpWord with
  | none => route.stop == route.target
  | some word =>
    let displacement := (route.target - route.stop).setWidth 21
    (fetchG Person.Program.Original.getL 0x8341c route.stop == some (.compressed, word)) &&
    decide (¬ Person.ConvHot.Dc.mem route.stop ∧ ¬ Person.ConvHot.Dq.mem route.stop) &&
    NoCompiler.ISA.RV64.Mixed.decodeFetched (.compressed, word) == some (.integer (.jal 0 displacement)) &&
    (route.stop + displacement.signExtend 64 == route.target) &&
    decide (aligned route.target 2)

private def entryFacts (route : AlignedEntry) : Prop :=
  route.burst ∈ alignedResidues ∧
  route.target = first route.burst.rows route.burst.stop ∧
  route.burst.baseReg = 15 ∧
  route.burst.finish - route.burst.start = 8 * route.residue - 8 ∧
  2 ≤ route.residue ∧ route.residue ≤ 7 ∧
  0xcaa66 ∉ route.rows.map Row.pc ∧ route.stop ≠ 0xcaa66

private noncomputable def entryCheck (route : AlignedEntry) : Bool :=
  checked (fetchG Person.Program.Original.getL 0x8341c) route.stop route.rows &&
  outsidePatches route.rows && confirms route.rows 300 (first route.rows route.stop) (entryPost route) &&
  decide (route.stop ∉ route.rows.map Row.pc) && entryJumpCheck route &&
  @decide (entryFacts route) (by unfold entryFacts; infer_instance)

private theorem alignedEntriesChecked : alignedEntries.all entryCheck = true := by decide +kernel

private theorem aligned_entry_checked {route : AlignedEntry}
    (site : route ∈ alignedEntries) :
    checked (fetchG Person.Program.Original.getL 0x8341c) route.stop route.rows = true ∧
    outsidePatches route.rows = true ∧
    confirms route.rows 300 (first route.rows route.stop) (entryPost route) = true ∧
    route.stop ∉ route.rows.map Row.pc ∧ entryJumpCheck route = true ∧ entryFacts route := by
  have h := List.all_eq_true.mp alignedEntriesChecked route site
  simp only [entryCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The six nontrivial residue-entry fragments install their first write
cursor and convert the count to the normalized burst count. -/
theorem aligned_entry_prep {route : AlignedEntry} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (site : route ∈ alignedEntries)
    (pc : s.integer.pc = first route.rows route.stop) (live : s.integer.exit = none)
    (run : RegionRun img P route.rows s t) :
    t.integer.reg route.burst.firstReg = s.integer.reg 10 ∧
    t.integer.reg 15 = s.integer.reg 10 - BitVec.ofNat 64 route.burst.start ∧
    t.integer.reg 12 = s.integer.reg 12 + BitVec.ofNat 64 (8 - route.residue) ∧
    t.integer.exit = none ∧ t.integer.mem = s.integer.mem := by
  obtain ⟨bound, unmodified, plan, separate, _, _⟩ := aligned_entry_checked site
  obtain ⟨σ, post, rep⟩ := observe (checks_both image bound unmodified) pc live separate plan run
  simp only [entryPost, Bool.and_eq_true, beq_iff_eq] at post
  obtain ⟨⟨⟨first, baseReg⟩, count⟩, memory⟩ := post
  have baseValue := regOut rep 15 baseReg
  change t.integer.reg 15 = s.integer.reg 10 + (-BitVec.ofNat 64 route.burst.start) at baseValue
  have saved := rep.2.2.2.2.1
  rw [memory] at saved
  exact ⟨regOut rep _ first, by bv_omega, regOut rep 12 count, rep.2.1, saved⟩

theorem aligned_entry_jump {route : AlignedEntry} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {word : BitVec 32}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) (site : route ∈ alignedEntries)
    (jump : route.jumpWord = some word)
    (pc : s.integer.pc = route.stop)
    (run : NoCompiler.ISA.RV64.Mixed.Step img P s t) : t.integer = s.integer.setPc route.target := by
  have h := (aligned_entry_checked site).2.2.2.2.1
  unfold entryJumpCheck at h
  rw [jump] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨original, zones⟩, decoded⟩, target⟩, alignment⟩ := h
  have old : Person.Program.Original.imgL.fetch route.stop = some (.compressed, word) := by
    rw [Person.Program.Original.fetchL]
    exact original
  have fetched : img.fetch s.integer.pc = some (.compressed, word) := by
    rw [pc]
    rcases image with rfl | rfl
    · exact old
    · exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans old
  have stepped := execInteger_of_bound fetched decoded run
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, pc, NoCompiler.ISA.RV64.Lowering.setReg_zero, target, alignment, ite_true] at stepped
  exact (Option.some.inj stepped).symm

def AlignedSelected (route : AlignedEntry) (s : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  s.integer.pc ∈ route.rows.map Row.pc ∨
  (s.integer.pc = route.stop ∧ route.jumpWord.isSome = true) ∨ WithLast AlignedBody alignedLast s

/-- The actual six nontrivial aligned residue routes, from their dispatch
target through the last write. All complete groups are handled by
induction, regardless of the total copy length. -/
theorem aligned_selected_frame {route : AlignedEntry} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {words : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (site : route ∈ alignedEntries)
    (entry : s.integer.pc = first route.rows route.stop) (live : s.integer.exit = none)
    (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (select : words % 8 = route.residue) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (AlignedSelected route) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨bound, untouched, _, separate, jumpCheck, facts⟩ := aligned_entry_checked site
  obtain ⟨burstSite, burstEntry, baseReg, width, lower, upper, outside, different⟩ := facts
  obtain ⟨u, uPc, block, tail⟩ := replay_region (checks_both image bound untouched) entry separate
    (fun _ h => Or.inl h) run
  obtain ⟨first, baseValue, preparedCount, uLive, mem⟩ := aligned_entry_prep image site entry live block
  obtain ⟨v, atBurst, vFirst, vBase, vCount, vLive, vMem, remainingRun⟩ :
    ∃ v : NoCompiler.ISA.RV64.Mixed.State, v.integer.pc = route.target ∧
      v.integer.reg route.burst.firstReg = u.integer.reg route.burst.firstReg ∧
      v.integer.reg 15 = u.integer.reg 15 ∧ v.integer.reg 12 = u.integer.reg 12 ∧
      v.integer.exit = none ∧ v.integer.mem = u.integer.mem ∧
      Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (AlignedSelected route) v t := by
    cases hj : route.jumpWord with
    | none =>
      unfold entryJumpCheck at jumpCheck
      rw [hj] at jumpCheck
      exact ⟨u, uPc.trans (beq_iff_eq.mp jumpCheck), rfl, rfl, rfl, uLive, rfl, tail⟩
    | some word =>
      obtain ⟨v, jump, rest⟩ := take_region_step tail (Or.inr (Or.inl ⟨uPc, by rw [hj]; rfl⟩))
      have jumped := aligned_entry_jump image site hj uPc jump
      refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_, rest⟩ <;> rw [jumped] <;>
        first | rfl | exact uLive
  obtain ⟨last, copy, final⟩ := split_run (D := WithLast AlignedBody alignedLast)
    (fun _ h => Or.inr (Or.inr h)) remainingRun
  have residueLe : route.residue ≤ words := select ▸ Nat.mod_le words 8
  have groups : 8 ∣ words - route.residue := by
    refine ⟨words / 8, ?_⟩
    have div := Nat.mod_add_div words 8
    omega
  have vCursor : v.integer.reg route.burst.firstReg =
      v.integer.reg route.burst.baseReg + BitVec.ofNat 64 route.burst.start := by
    rw [vFirst, first, baseReg, vBase, baseValue]
    bv_omega
  have remaining : v.integer.reg 12 = BitVec.ofNat 64 (words - route.residue + 8) := by
    rw [vCount, preparedCount, count, ← BitVec.ofNat_add]
    have exactCount : words + (8 - route.residue) = words - route.residue + 8 := by omega
    rw [exactCount]
  have total : route.burst.finish - route.burst.start + 8 * (words - route.residue) + 8 = 8*words := by omega
  obtain ⟨lastPc, frame⟩ := aligned_residue_complete image burstSite (atBurst.trans burstEntry)
    vLive vCursor remaining groups (by rwa [total]) copy
  have stop := ended_run final (show ¬ AlignedSelected route last by
    intro enabled
    unfold AlignedSelected at enabled
    rw [lastPc] at enabled
    rcases enabled with h | h | h
    · exact outside h
    · exact different h.1.symm
    · have finished : ¬ ((0xcaa66 : Word) ∈ alignedBurst.map Row.pc ∨
          (0xcaa66 : Word) = 0xcaa4c ∨ (0xcaa66 : Word) ∈ alignedCarry.map Row.pc ∨
          (0xcaa66 : Word) = 0xcaa62) ∧ (0xcaa66 : Word) ∉ alignedLast.map Row.pc := by decide +kernel
      unfold WithLast AlignedBody at h
      rw [lastPc] at h
      exact h.elim finished.1 finished.2)
  rw [stop]
  refine ⟨lastPc, ?_⟩
  intro x protectedByte
  have boundAtEntry : route.burst.finish - route.burst.start +
      8*(words - route.residue) + 8 ≤ (x - v.integer.reg route.burst.firstReg).toNat := by
    rwa [vFirst, first, total]
  rw [frame x boundAtEntry, vMem, mem]

def alignedDispatch : List Row :=
  [⟨0xca9e8, (.ordinary, 0x00767793)⟩,
   ⟨0xca9ec, (.ordinary, 0xfffb3717)⟩,
   ⟨0xca9f0, (.ordinary, 0xa7470713)⟩,
   ⟨0xca9f4, (.compressed, 0x078a)⟩,
   ⟨0xca9f6, (.compressed, 0x97ba)⟩]

private def alignedDispatchPost (σ : Side) : Bool :=
  Gen.get σ 10 == .var 10 && Gen.get σ 12 == .var 12 &&
    Gen.get σ 14 == .lit 0x7d460 &&
    Gen.get σ 15 == .rop .add (.rop .mul (.lit 4) (.rop .and (.var 12) (.lit 7))) (.lit 0x7d460) &&
    σ.mem == .mvar 0

/-- The real aligned helper computes the jump-table index from the low
three bits of its word count. The actual table load and jump use the
separate immutable-table theorem. -/
theorem aligned_dispatch_setup {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xca9e8) (live : s.integer.exit = none)
    (run : RegionRun img P alignedDispatch s t) :
    t.integer.reg 10 = s.integer.reg 10 ∧ t.integer.reg 12 = s.integer.reg 12 ∧
    t.integer.reg 14 = 0x7d460 ∧
    t.integer.reg 15 = 0x7d460 + BitVec.ofNat 64 (4 * ((s.integer.reg 12).toNat % 8)) ∧
    t.integer.mem = s.integer.mem := by
  have bound : checked img.fetch 0xca9f8 alignedDispatch = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨σ, h, rep⟩ := observe (post := alignedDispatchPost) bound pc live
    (by decide +kernel) (by decide +kernel) run
  simp only [alignedDispatchPost, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨dst, count⟩, table⟩, row⟩, memory⟩ := h
  have actual := regOut rep 15 row
  change t.integer.reg 15 = 4 * (s.integer.reg 12 &&& 7) + 0x7d460 at actual
  have mask : (s.integer.reg 12 &&& (7 : Word)) =
      BitVec.ofNat 64 ((s.integer.reg 12).toNat % 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (s.integer.reg 12).toNat &&& 7 =
      (BitVec.ofNat 64 ((s.integer.reg 12).toNat % 8)).toNat
    rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : (s.integer.reg 12).toNat % 8 < 2 ^ 64)]
  have saved := rep.2.2.2.2.1
  rw [memory] at saved
  refine ⟨regOut rep 10 dst, regOut rep 12 count, regOut rep 14 table, ?_, saved⟩
  rw [actual, mask, BitVec.ofNat_mul]
  bv_omega

theorem alignedWithLastSupported (s : NoCompiler.ISA.RV64.Mixed.State)
    (inside : WithLast AlignedBody alignedLast s) : MemcpyPC s.integer.pc := by
  rcases inside with body | ending
  · exact alignedSupported s body
  · have h : (alignedLast.map Row.pc).all isMemcpyPC = true := by decide +kernel
    exact isMemcpyPC_sound (List.all_eq_true.mp h _ ending)

theorem alignedSelectedSupported {route : AlignedEntry} (site : route ∈ alignedEntries)
    (s : NoCompiler.ISA.RV64.Mixed.State) (inside : AlignedSelected route s) : MemcpyPC s.integer.pc := by
  have table : alignedEntries.all (fun r =>
      (r.rows.map Row.pc).all isMemcpyPC && isMemcpyPC r.stop) = true := by decide +kernel
  have h := List.all_eq_true.mp table route site
  simp only [Bool.and_eq_true] at h
  rcases inside with prep | jump | body
  · exact isMemcpyPC_sound (List.all_eq_true.mp h.1 _ prep)
  · rw [jump.1]
    exact isMemcpyPC_sound h.2
  · exact alignedWithLastSupported s body

/-- The six aligned residue routes as permission-checked Linux runs,
including all full bursts and the actual final write. -/
theorem aligned_selected_process_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {route : AlignedEntry} {s t : NoCompiler.Deployment.Linux.Config OS} {words : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (site : route ∈ alignedEntries)
    (entry : s.cpu.integer.pc = first route.rows route.stop) (live : s.cpu.integer.exit = none)
    (count : s.cpu.integer.reg 12 = BitVec.ofNat 64 words)
    (select : words % 8 = route.residue) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => AlignedSelected route c.cpu) s t) :
    t.cpu.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.cpu.integer.reg 10).toNat →
      t.cpu.integer.mem x = s.cpu.integer.mem x :=
  aligned_selected_frame image site entry live count select finite
    (memcpy_process_run image (alignedSelectedSupported site) run)

private theorem finish_aligned {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) (entry : s.integer.pc = 0xcaa64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (WithLast AlignedBody alignedLast) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8 ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  have checkedLast : checked img.fetch 0xcaa66 alignedLast = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨w, atPc, lastRun, endRun⟩ := replay_region checkedLast entry (by decide +kernel)
    (fun _ => Or.inr) run
  have last := ended_run endRun (show ¬ WithLast AlignedBody alignedLast w by
    unfold WithLast AlignedBody
    rw [atPc]
    decide +kernel)
  have live := live_at_start lastRun (by rw [entry]; decide +kernel)
  have frame := last_word_frame (rows := alignedLast) (stop := 0xcaa66)
    (by unfold lastWordSites; simp) image entry live lastRun
  rw [last]
  exact ⟨atPc, frame.2.2.2⟩

theorem after_aligned_backedge {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) (entry : s.integer.pc = 0xcaa62)
    (live : s.integer.exit = none) (cursor : s.integer.reg 10 = s.integer.reg 15 + 16)
    (count : s.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (multiple : 8 ∣ n) (finite : 8*n < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (WithLast AlignedBody alignedLast) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*n - 8 ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨u, jump, tail⟩ := take_region_step run (.inl (.inr (.inr (.inr entry))))
  have jumped := aligned_backedge image entry jump
  obtain ⟨v, body, pending⟩ := split_run (D := AlignedBody) (fun _ => Or.inl) tail
  obtain ⟨endPc, next, _, bodyFrame⟩ := aligned_body_frame image
    (by rw [jumped]; rfl) (by rw [jumped, State.setPc_exit]; exact live)
    (by simp only [jumped, State.setPc_reg, cursor])
    (by rw [jumped, State.setPc_reg, count]) positive multiple finite body
  obtain ⟨atReturn, lastFrame⟩ := finish_aligned image endPc pending
  have minCount : 8 ≤ n := Nat.le_of_dvd positive multiple
  have atStart : u.integer.reg 10 = s.integer.reg 10 := by rw [jumped, State.setPc_reg]
  refine ⟨atReturn, ?_⟩
  intro x outside
  have lastOutside : 8 ≤ (x - v.integer.reg 10).toNat := by
    rw [next, atStart]
    exact limitWord (index := 8*n - 16) (bound := 8*n - 8) (by omega) (by omega) outside
  have bodyOutside : 8*n - 16 ≤ (x - u.integer.reg 10).toNat := by rw [atStart]; omega
  rw [lastFrame x lastOutside, bodyFrame x bodyOutside, jumped, State.setPc_mem]

private def alignedCarryOne : List Row := alignedCarry.drop 3

private theorem aligned_carry_one {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa58) (live : s.integer.exit = none)
    (run : RegionRun img P alignedCarryOne s t) :
    t.integer.reg 10 = s.integer.reg 15 + 16 ∧ t.integer.reg 15 = s.integer.reg 15 ∧
    t.integer.reg 12 = s.integer.reg 12 ∧ t.integer.exit = none ∧
    ∀ x, 8 ≤ (x - s.integer.reg 13).toNat → t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcaa62 alignedCarryOne = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  let post (σ : Side) :=
    Gen.get σ 10 == plus 15 16 && Gen.get σ 15 == .var 15 && Gen.get σ 12 == .var 12 &&
    base σ.mem == .mvar 0 && stores σ.mem == [(.var 13, 8)]
  obtain ⟨σ, h, rep⟩ := observe (post := post) check entry live
    (by decide +kernel) (by decide +kernel) run
  simp only [post, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨a0, a5⟩, count⟩, root⟩, footprint⟩ := h
  refine ⟨regOut rep 10 a0, regOut rep 15 a5, regOut rep 12 count, rep.2.1, ?_⟩
  intro x outside
  refine memOut rep root (fun p hp => ?_)
  rw [footprint] at hp
  have eq := List.mem_singleton.mp hp
  subst p
  exact outside

private theorem carry_subset (s : NoCompiler.ISA.RV64.Mixed.State) (h : s.integer.pc ∈ alignedCarryOne.map Row.pc) :
    WithLast AlignedBody alignedLast s := by
  obtain ⟨row, member, eq⟩ := List.mem_map.mp h
  exact .inl (.inr (.inr (.inl (List.mem_map.mpr ⟨row, List.mem_of_mem_drop member, eq⟩))))

theorem aligned_carry_route {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {n : Nat} (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa4e) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 15)
    (count : s.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (groups : 8 ∣ n) (finite : 8*(n+1) < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (WithLast AlignedBody alignedLast) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*(n+1) ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcaa62 alignedCarry = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨u, cut, block, rest⟩ := replay_region check entry (by decide +kernel)
    (fun _ h => .inl (.inr (.inr (.inl h)))) run
  obtain ⟨a0, a5, a2, uLive, firstFrame⟩ := aligned_carry image entry live cursor block
  have inv : u.integer.reg 10 = u.integer.reg 15 + 16 := by rw [a0, a5]
  obtain ⟨finish, frame⟩ := after_aligned_backedge image cut uLive inv (a2.trans count)
    positive groups (by omega) rest
  have minCount := Nat.le_of_dvd positive groups
  refine ⟨finish, ?_⟩
  intro x outside
  have restOutside : 8*n - 8 ≤ (x - u.integer.reg 10).toNat := by
    rw [a0]
    exact limitWord (index := 16) (by omega) finite outside
  rw [frame x restOutside, firstFrame x (by omega)]

theorem aligned_carry_one_route {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {n : Nat} (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa58) (live : s.integer.exit = none)
    (cursor : s.integer.reg 13 = s.integer.reg 15 + 8)
    (count : s.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (groups : 8 ∣ n) (finite : 8*n < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (WithLast AlignedBody alignedLast) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*n ≤ (x - s.integer.reg 13).toNat →
      t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcaa62 alignedCarryOne = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨u, cut, block, rest⟩ := replay_region check entry (by decide +kernel) carry_subset run
  obtain ⟨a0, a5, a2, uLive, firstFrame⟩ := aligned_carry_one image entry live block
  have inv : u.integer.reg 10 = u.integer.reg 15 + 16 := by rw [a0, a5]
  obtain ⟨finish, frame⟩ := after_aligned_backedge image cut uLive inv (a2.trans count)
    positive groups finite rest
  have minCount := Nat.le_of_dvd positive groups
  refine ⟨finish, ?_⟩
  intro x outside
  have start : u.integer.reg 10 = s.integer.reg 13 + 8 := by rw [a0, cursor]; bv_omega
  have restOutside : 8*n - 8 ≤ (x - u.integer.reg 10).toNat := by
    rw [start]
    exact limitWord (index := 8) (by omega) finite outside
  rw [frame x restOutside, firstFrame x (by omega)]

private def alignedZeroPrep : List Row :=
  [⟨0xcaac2, (.ordinary, 0x0005b803)⟩,
   ⟨0xcaac6, (.compressed, 0x86aa)⟩,
   ⟨0xcaac8, (.ordinary, 0xff850793)⟩]

private def alignedOneCount : List Row :=
  [⟨0xcaa68, (.compressed, 0x167d)⟩, ⟨0xcaa6a, (.compressed, 0x6198)⟩]

private def alignedOnePrep : List Row :=
  [⟨0xcaa6e, (.compressed, 0x05a1)⟩, ⟨0xcaa70, (.compressed, 0x87aa)⟩]

private def preservedRegs (values : List (Reg × Tm)) (σ : Side) : Bool :=
  (values.all fun (r, e) => Gen.get σ r.val == e) && σ.mem == .mvar 0

theorem observe_reg_only {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {rows : List Row} {stop : Word} {values : List (Reg × Tm)}
    (bound : checked img.fetch stop rows = true)
    (entry : s.integer.pc = first rows stop) (live : s.integer.exit = none)
    (separate : stop ∉ rows.map Row.pc)
    (plan : confirms rows 300 (first rows stop) (preservedRegs values) = true)
    (run : RegionRun img P rows s t) :
    (∀ r term, (r, term) ∈ values → t.integer.reg r = term.W (blockEnv s.integer)) ∧
    t.integer.exit = none ∧ t.integer.mem = s.integer.mem := by
  obtain ⟨σ, post, rep⟩ := observe bound entry live separate plan run
  simp only [preservedRegs, Bool.and_eq_true, beq_iff_eq] at post
  have mem := rep.2.2.2.2.1
  rw [post.2] at mem
  exact ⟨fun r tm inList => regOut rep r (beq_iff_eq.mp (List.all_eq_true.mp post.1 _ inList)), rep.2.1, mem⟩

theorem direct_jump {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {pc to : Word} {word : BitVec 32} {off : BitVec 21}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = pc)
    (fetch : fetchG Person.Program.Original.getL 0x8341c pc = some (.compressed, word))
    (zones : ¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc)
    (decode : NoCompiler.ISA.RV64.Mixed.decodeFetched (.compressed, word) = some (.integer (.jal 0 off)))
    (target : pc + off.signExtend 64 = to) (alignedPc : aligned to 2)
    (step : NoCompiler.ISA.RV64.Mixed.Step img P s t) : t.integer = s.integer.setPc to := by
  have left : Person.Program.Original.imgL.fetch pc = some (.compressed, word) := by rwa [Person.Program.Original.fetchL]
  have fetched : img.fetch s.integer.pc = some (.compressed, word) := by
    rw [entry]
    rcases image with rfl | rfl
    · exact left
    · exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans left
  have h := execInteger_of_bound fetched decode step
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, entry, NoCompiler.ISA.RV64.Lowering.setReg_zero, target, alignedPc, ite_true] at h
  exact (Option.some.inj h).symm

def alignedSmallPCs : List Word :=
  [0xcaac0, 0xcaacc, 0xcaa6c, 0xcaa72] ++
    alignedZeroPrep.map Row.pc ++ alignedOneCount.map Row.pc ++ alignedOnePrep.map Row.pc

def AlignedSmall (s : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  s.integer.pc ∈ alignedSmallPCs ∨ WithLast AlignedBody alignedLast s

private theorem closeSmall {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {dst : Word} {n : Nat}
    (continuation : ∀ u, Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) (WithLast AlignedBody alignedLast) s u →
      u.integer.pc = 0xcaa66 ∧ ∀ x, n ≤ (x - dst).toNat → u.integer.mem x = s.integer.mem x)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) AlignedSmall s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, n ≤ (x - dst).toNat → t.integer.mem x = s.integer.mem x := by
  obtain ⟨u, first, rest⟩ := split_run (D := WithLast AlignedBody alignedLast) (fun _ => Or.inr) run
  have checked := continuation u first
  have final := ended_run rest (show ¬ AlignedSmall u by
    unfold AlignedSmall WithLast AlignedBody
    rw [checked.1]
    decide +kernel)
  rwa [final]

/-- The aligned residue-zero entry. A libc memcpy calls the helper with
positive count, so this case peels one word before the full-burst loop. -/
theorem aligned_zero_frame {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State} {words : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaac0) (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (groups : 8 ∣ words) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) AlignedSmall s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  have enabled : AlignedSmall s := .inl (by rw [entry]; decide +kernel)
  obtain ⟨u, firstStep, tail⟩ := take_region_step run enabled
  have branch := branch_step (raw := (.compressed, 0x0000d25d)) (op := .beq) (r := 12) (q := 0)
    (off := -90) image entry (by decide +kernel) (by decide) (by decide) firstStep
  have w := BitVec.toNat_ofNat (w := 64) words
  rw [Nat.mod_eq_of_lt (by omega)] at w
  have nz : s.integer.reg 12 ≠ 0 := by
    rw [count]
    intro eq
    rw [eq] at w
    change 0 = words at w
    omega
  have prepPc : u.integer.pc = 0xcaac2 := by
    rw [branch]
    simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nz,
      Bool.false_eq_true, ite_false]
    rfl
  have bound : checked img.fetch 0xcaacc alignedZeroPrep = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  have cover (z : NoCompiler.ISA.RV64.Mixed.State) (h : z.integer.pc ∈ alignedZeroPrep.map Row.pc) : AlignedSmall z :=
    .inl (by
      simp only [alignedSmallPCs, List.mem_append]
      exact .inl (.inl (.inr h)))
  obtain ⟨v, vPc, block, rest⟩ := replay_region bound prepPc (by decide +kernel) cover tail
  have uLive := live_at_start block (by rw [prepPc]; decide +kernel)
  obtain ⟨regs, vLive, memory⟩ := observe_reg_only (values :=
      [(13, .var 10), (15, plus 10 (-8)), (12, .var 12)]) bound prepPc uLive
      (by decide +kernel) (by decide +kernel) block
  have dst := regs 13 (.var 10) (by simp)
  have a5 := regs 15 (plus 10 (-8)) (by simp)
  have remain := regs 12 (.var 12) (by simp)
  change v.integer.reg 13 = u.integer.reg 10 at dst
  change v.integer.reg 15 = u.integer.reg 10 + (-8#64) at a5
  change v.integer.reg 12 = u.integer.reg 12 at remain
  obtain ⟨q, jump, rest⟩ := take_region_step rest (.inl (by rw [vPc]; decide +kernel))
  have atLoop := direct_jump (word := 0x0000b771) (off := -116) (to := 0xcaa58)
    image vPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
  have qCursor : q.integer.reg 13 = q.integer.reg 15 + 8 := by
    rw [atLoop, State.setPc_reg, State.setPc_reg, dst, a5]
    bv_omega
  have qCount : q.integer.reg 12 = BitVec.ofNat 64 words := by
    rw [atLoop, State.setPc_reg, remain, branch, State.setPc_reg, count]
  obtain ⟨ending, frame⟩ := closeSmall (n := 8*words)
    (fun _ path => aligned_carry_one_route image (by rw [atLoop]; rfl)
      (by rw [atLoop, State.setPc_exit]; exact vLive) qCursor qCount positive groups finite path) rest
  refine ⟨ending, ?_⟩
  intro x outside
  have enough : 8*words ≤ (x - q.integer.reg 13).toNat := by
    rwa [atLoop, State.setPc_reg, dst, branch, State.setPc_reg]
  rw [frame x enough, atLoop, State.setPc_mem, memory, branch, State.setPc_mem]

/-- The aligned residue-one entry either writes the single pending word
or enters the carrier followed by the complete eight-word loop. -/
theorem aligned_one_frame {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State} {words : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa68) (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (select : words % 8 = 1) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) AlignedSmall s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  have bound : checked img.fetch 0xcaa6c alignedOneCount = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  have cover (z : NoCompiler.ISA.RV64.Mixed.State) (h : z.integer.pc ∈ alignedOneCount.map Row.pc) : AlignedSmall z :=
    .inl (by
      simp only [alignedSmallPCs, List.mem_append]
      exact .inl (.inr h))
  obtain ⟨u, uPc, block, tail⟩ := replay_region bound entry (by decide +kernel) cover run
  have live := live_at_start block (by rw [entry]; decide +kernel)
  obtain ⟨regs, _, mem⟩ := observe_reg_only (values := [(10, .var 10), (12, plus 12 (-1))])
    bound entry live (by decide +kernel) (by decide +kernel) block
  have dst := regs 10 (.var 10) (by simp)
  change u.integer.reg 10 = s.integer.reg 10 at dst
  have rem := regs 12 (plus 12 (-1)) (by simp)
  change u.integer.reg 12 = s.integer.reg 12 + (-1#64) at rem
  have oneLe : 1 ≤ words := select ▸ Nat.mod_le words 8
  have remaining : u.integer.reg 12 = BitVec.ofNat 64 (words - 1) := by
    rw [rem, count]
    have sub : BitVec.ofNat 64 words + (-1#64) = BitVec.ofNat 64 words - 1#64 := by bv_omega
    rw [sub]
    exact BitVec.ofNat_sub_ofNat_of_le (w := 64) words 1 (by decide) oneLe
  obtain ⟨v, step, rest⟩ := take_region_step tail (.inl (by rw [uPc]; decide +kernel))
  have branch := branch_step (raw := (.compressed, 0x0000de65)) (op := .beq) (r := 12) (q := 0)
    (off := -8) image uPc (by decide +kernel) (by decide) (by decide) step
  by_cases only : words = 1
  · have ready : v.integer.pc = 0xcaa64 := by rw [branch, remaining, only]; rfl
    obtain ⟨ending, frame⟩ := closeSmall (n := 8) (fun _ path => finish_aligned image ready path) rest
    refine ⟨ending, ?_⟩
    intro x away
    have enough : 8 ≤ (x - v.integer.reg 10).toNat := by
      rw [branch, State.setPc_reg, dst]
      simpa only [only] using away
    rw [frame x enough, branch, State.setPc_mem, mem]
  · have positive : 0 < words - 1 := by omega
    have groups : 8 ∣ words - 1 := by
      refine ⟨words / 8, ?_⟩
      have div := Nat.mod_add_div words 8
      omega
    have i := BitVec.toNat_ofNat (w := 64) (words - 1)
    rw [Nat.mod_eq_of_lt (by omega)] at i
    have nonzero : u.integer.reg 12 ≠ 0 := by
      rw [remaining]
      intro e
      rw [e] at i
      change 0 = words - 1 at i
      omega
    have prepPc : v.integer.pc = 0xcaa6e := by
      rw [branch]
      simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nonzero,
        Bool.false_eq_true, ite_false]
      rfl
    have nextBound : checked img.fetch 0xcaa72 alignedOnePrep = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    have cover (z : NoCompiler.ISA.RV64.Mixed.State) (h : z.integer.pc ∈ alignedOnePrep.map Row.pc) : AlignedSmall z :=
      .inl (by
        simp only [alignedSmallPCs, List.mem_append]
        exact .inr h)
    obtain ⟨w, wPc, prep, after⟩ := replay_region nextBound prepPc (by decide +kernel) cover rest
    have vLive := live_at_start prep (by rw [prepPc]; decide +kernel)
    obtain ⟨out, wLive, wMem⟩ := observe_reg_only (values :=
        [(10, .var 10), (15, .var 10), (12, .var 12)]) nextBound prepPc vLive
        (by decide +kernel) (by decide +kernel) prep
    have w0 : w.integer.reg 10 = v.integer.reg 10 := out 10 (.var 10) (by simp)
    have w5 : w.integer.reg 15 = v.integer.reg 10 := out 15 (.var 10) (by simp)
    have w2 : w.integer.reg 12 = v.integer.reg 12 := out 12 (.var 12) (by simp)
    obtain ⟨q, jump, body⟩ := take_region_step after (.inl (by rw [wPc]; decide +kernel))
    have jumped := direct_jump (word := 0x0000bff1) (off := -36) (to := 0xcaa4e)
      image wPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    have q0 : q.integer.reg 10 = s.integer.reg 10 := by rw [jumped, State.setPc_reg, w0, branch, State.setPc_reg, dst]
    have q5 : q.integer.reg 10 = q.integer.reg 15 := by rw [jumped, State.setPc_reg, State.setPc_reg, w0, w5]
    have q2 : q.integer.reg 12 = BitVec.ofNat 64 (words - 1) := by
      rw [jumped, State.setPc_reg, w2, branch, State.setPc_reg, remaining]
    have total : words - 1 + 1 = words := by omega
    obtain ⟨ending, frame⟩ := closeSmall (n := 8*(words - 1 + 1))
      (fun _ path => aligned_carry_route image (by rw [jumped]; rfl)
        (by rw [jumped, State.setPc_exit]; exact wLive) q5 q2 positive groups (by rwa [total]) path) body
    refine ⟨ending, ?_⟩
    intro x away
    have enough : 8*(words - 1 + 1) ≤ (x - q.integer.reg 10).toNat := by rwa [q0, total]
    rw [frame x enough, jumped, State.setPc_mem, wMem, branch, State.setPc_mem, mem]

def AlignedDispatched (s : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  AlignedSmall s ∨ ∃ route ∈ alignedEntries, AlignedSelected route s

private theorem alignedDispatchedEnd (s : NoCompiler.ISA.RV64.Mixed.State) (pc : s.integer.pc = 0xcaa66) :
    ¬ AlignedDispatched s := by
  have bodyEnd : ¬ WithLast AlignedBody alignedLast s := by
    unfold WithLast AlignedBody
    rw [pc]
    decide +kernel
  intro active
  rcases active with (small | body) | ⟨route, site, selected⟩
  · rw [pc] at small
    exact (by decide +kernel : (0xcaa66 : Word) ∉ alignedSmallPCs) small
  · exact bodyEnd body
  · obtain ⟨_, _, _, _, _, _, outside, different⟩ := (aligned_entry_checked site).2.2.2.2.2
    rcases selected with prep | jump | body
    · rw [pc] at prep
      exact outside prep
    · exact different (jump.1.symm.trans pc)
    · exact bodyEnd body

private theorem aligned_selected_at {r : Nat} (lo : 2 ≤ r) (hi : r < 8) :
    ∃ route ∈ alignedEntries, route.residue = r ∧
      Person.Program.Tensor.EvalFrame.wordcopyTargets[r]? = some (first route.rows route.stop) := by
  have cases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases cases with h | h | h | h | h | h <;> subst r
  · exact ⟨alignedEntries[0], List.getElem_mem (by decide), rfl, rfl⟩
  · exact ⟨alignedEntries[1], List.getElem_mem (by decide), rfl, rfl⟩
  · exact ⟨alignedEntries[2], List.getElem_mem (by decide), rfl, rfl⟩
  · exact ⟨alignedEntries[3], List.getElem_mem (by decide), rfl, rfl⟩
  · exact ⟨alignedEntries[4], List.getElem_mem (by decide), rfl, rfl⟩
  · exact ⟨alignedEntries[5], List.getElem_mem (by decide), rfl, rfl⟩

/-- Frame from any actual aligned-helper dispatch target, for all positive
word counts whose byte length fits in a machine word. -/
theorem aligned_dispatched_frame {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {words : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (selected : Person.Program.Tensor.EvalFrame.wordcopyTargets[words % 8]? = some s.integer.pc)
    (live : s.integer.exit = none) (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) AlignedDispatched s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  by_cases r0 : words % 8 = 0
  · rw [r0] at selected
    have pc : s.integer.pc = 0xcaac0 := (Option.some.inj selected).symm
    obtain ⟨u, body, rest⟩ := split_run (D := AlignedSmall) (fun _ => Or.inl) run
    have result := aligned_zero_frame image pc count positive (Nat.dvd_of_mod_eq_zero r0) finite body
    rwa [ended_run rest (alignedDispatchedEnd u result.1)]
  by_cases r1 : words % 8 = 1
  · rw [r1] at selected
    have pc : s.integer.pc = 0xcaa68 := (Option.some.inj selected).symm
    obtain ⟨u, body, rest⟩ := split_run (D := AlignedSmall) (fun _ => Or.inl) run
    have result := aligned_one_frame image pc count r1 finite body
    rwa [ended_run rest (alignedDispatchedEnd u result.1)]
  obtain ⟨route, site, residue, table⟩ := aligned_selected_at (r := words % 8)
    (by omega) (Nat.mod_lt words (by decide))
  have pc := Option.some.inj (selected.symm.trans table)
  obtain ⟨u, body, rest⟩ := split_run (D := AlignedSelected route)
    (fun _ h => Or.inr ⟨route, site, h⟩) run
  have result := aligned_selected_frame image site pc live count residue.symm finite body
  rwa [ended_run rest (alignedDispatchedEnd u result.1)]

def alignedLookup : List Row :=
  [⟨0xca9f8, (.compressed, 0x439c)⟩, ⟨0xca9fa, (.compressed, 0x97ba)⟩]

private theorem read_aligned_target {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {i : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xca9f8) (live : s.integer.exit = none)
    (row : s.integer.reg 15 = 0x7d460 + BitVec.ofNat 64 (4*i)) (base : s.integer.reg 14 = 0x7d460)
    (run : RegionRun img P alignedLookup s t) :
    t.integer.reg 15 = Person.Program.Tensor.EvalFrame.wordcopyTarget s.integer.mem i ∧
    t.integer.reg 10 = s.integer.reg 10 ∧ t.integer.reg 12 = s.integer.reg 12 ∧
    t.integer.mem = s.integer.mem := by
  have check : checked img.fetch 0xca9fc alignedLookup = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  let expr : Tm := .rop .add (.var 14) (.ld .lw (.mvar 0) (.var 15))
  obtain ⟨out, _, saved⟩ := observe_reg_only (values := [(15, expr), (10, .var 10), (12, .var 12)])
    check entry live (by decide +kernel) (by decide +kernel) run
  have target := out 15 expr (by simp)
  change t.integer.reg 15 = s.integer.reg 14 + loadVal .lw s.integer.mem (s.integer.reg 15) at target
  refine ⟨?_, out 10 (.var 10) (by simp), out 12 (.var 12) (by simp), saved⟩
  rw [target, row, base, Person.Program.Tensor.EvalFrame.wordcopyTarget]

private theorem aligned_dispatch_jump {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {target : Word} (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xca9fc) (planned : s.integer.reg 15 = target)
    (valid : target ∈ Person.Program.Tensor.EvalFrame.wordcopyTargets)
    (step : NoCompiler.ISA.RV64.Mixed.Step img P s t) :
    t.integer = s.integer.setPc target := by
  have old : Person.Program.Original.imgL.fetch 0xca9fc = some (.compressed, 0x8782) := by
    rw [Person.Program.Original.fetchL]
    decide +kernel
  have fetch : img.fetch s.integer.pc = some (.compressed, 0x8782) := by
    rw [entry]
    rcases image with rfl | rfl
    · exact old
    · exact (Person.ConvHot.hfetch _ (by decide) (by decide)).symm.trans old
  have decode : NoCompiler.ISA.RV64.Mixed.decodeFetched (.compressed, 0x8782) = some (.integer (.jalr 0 15 0)) := by decide
  have h := execInteger_of_bound fetch decode step
  have maskOk : Person.Program.Tensor.EvalFrame.wordcopyTargets.all (fun p => ((p + (0 : Word)) &&& ~~~1) == p) = true := by
    decide +kernel
  have mask := beq_iff_eq.mp (List.all_eq_true.mp maskOk _ valid)
  have alignOk : Person.Program.Tensor.EvalFrame.wordcopyTargets.all (fun p => decide (aligned p 2)) = true := by decide +kernel
  have good := of_decide_eq_true (List.all_eq_true.mp alignOk _ valid)
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, planned, NoCompiler.ISA.RV64.Lowering.setReg_zero] at h
  change (if aligned ((target + (0 : Word)) &&& ~~~1) 2
    then some (s.integer.setPc ((target + (0 : Word)) &&& ~~~1)) else none) =
    some t.integer at h
  rw [mask, ite_eq_left good] at h
  exact (Option.some.inj h).symm

def AlignedWordcopyPC (s : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  s.integer.pc ∈ (alignedDispatch ++ alignedLookup).map Row.pc ∨
    s.integer.pc = 0xca9fc ∨ AlignedDispatched s

/-- Complete aligned helper from its ELF entry through the last store and
up to the return instruction. The actual jump-table bytes select the
residue route, and every positive word length is covered. -/
theorem aligned_wordcopy_frame {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {words : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xca9e8) (live : s.integer.exit = none)
    (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (finite : 8*words < 2 ^ 64)
    (bytes : ∀ j < 32, s.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
      (Person.Program.Original.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) AlignedWordcopyPC s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  have pre : checked img.fetch 0xca9f8 alignedDispatch = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  have coversPre (a : NoCompiler.ISA.RV64.Mixed.State) (h : a.integer.pc ∈ alignedDispatch.map Row.pc) :
      AlignedWordcopyPC a := by
    refine Or.inl ?_
    rw [List.map_append]
    exact List.mem_append_left _ h
  obtain ⟨u, cut, prep, rest⟩ := replay_region pre entry (by decide +kernel) coversPre run
  obtain ⟨u0, u2, uBase, uRow, uMem⟩ := aligned_dispatch_setup image entry live prep
  have look : checked img.fetch 0xca9fc alignedLookup = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  have coversLookup (a : NoCompiler.ISA.RV64.Mixed.State) (h : a.integer.pc ∈ alignedLookup.map Row.pc) :
      AlignedWordcopyPC a := by
    refine Or.inl ?_
    rw [List.map_append]
    exact List.mem_append_right _ h
  obtain ⟨v, vPc, lookup, after⟩ := replay_region look cut (by decide +kernel) coversLookup rest
  have uLive := live_at_start lookup (by rw [cut]; decide +kernel)
  have uIndex : u.integer.reg 15 = 0x7d460 + BitVec.ofNat 64 (4*(words % 8)) := by
    rw [uRow, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : words < 2 ^ 64)]
  obtain ⟨vPtr, v0, v2, vMem⟩ := read_aligned_target image cut uLive uIndex uBase lookup
  obtain ⟨z, jump, copied⟩ := take_region_step after (.inr (.inl vPc))
  have table := Person.Program.Tensor.EvalFrame.wordcopy_target_at (m := u.integer.mem) (i := words % 8) (Nat.mod_lt _ (by decide))
    (by rw [uMem]; exact bytes)
  have targetMem : Person.Program.Tensor.EvalFrame.wordcopyTarget u.integer.mem (words % 8) ∈ Person.Program.Tensor.EvalFrame.wordcopyTargets :=
    List.mem_of_getElem? table
  have jumped := aligned_dispatch_jump image vPc vPtr targetMem jump
  have zLive : z.integer.exit = none := by
    rw [jumped, State.setPc_exit]
    cases jump with
    | exec _ _ yes _ _ => exact yes
  obtain ⟨completed, body, last⟩ := split_run (D := AlignedDispatched) (fun _ => Or.inr ∘ Or.inr) copied
  have z0 : z.integer.reg 10 = s.integer.reg 10 := by rw [jumped, State.setPc_reg, v0, u0]
  have z2 : z.integer.reg 12 = BitVec.ofNat 64 words := by rw [jumped, State.setPc_reg, v2, u2, count]
  obtain ⟨done, frame⟩ := aligned_dispatched_frame image (by rw [jumped]; exact table)
    zLive z2 positive finite body
  have ends := ended_run last (show ¬ AlignedWordcopyPC completed by
    intro inside
    rcases inside with prep | dispatch | bodyAgain
    · rw [done] at prep
      exact (by decide +kernel : (0xcaa66 : Word) ∉ (alignedDispatch ++ alignedLookup).map Row.pc) prep
    · rw [done] at dispatch
      contradiction
    · exact alignedDispatchedEnd completed done bodyAgain)
  rw [ends]
  refine ⟨done, ?_⟩
  intro x away
  have outside : 8*words ≤ (x - z.integer.reg 10).toNat := by rwa [z0]
  rw [frame x outside, jumped, State.setPc_mem, vMem, uMem]

end Person.Program.Runtime.Memcpy
