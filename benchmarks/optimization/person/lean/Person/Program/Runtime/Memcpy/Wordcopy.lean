import Person.Program.Runtime.Memcpy.WordcopyAligned
open NoCompiler.ISA.RV64.Rel

/-! # libc's forward word-copy helpers: the unaligned helper and both in the Linux semantics

The unaligned helper's routes, `wordcopy_process_frame` (both helpers as permission-checked Linux
runs) and `wordcopy_keeps_regs`. -/

namespace Person.Program.Runtime.Memcpy
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open NoCompiler.ISA.RV64.Rel.MixedBlock
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
open Person.Program.Tensor.EvalFrame (isMemcpyPC isMemcpyPC_sound MemcpyPC memcpy_process_run)

def unalignedSetup : List Row :=
  [⟨0xcaace, (.ordinary, 0x0075f793)⟩,
   ⟨0xcaad2, (.ordinary, 0x0037981b)⟩,
   ⟨0xcaad6, (.ordinary, 0x00379313)⟩,
   ⟨0xcaada, (.ordinary, 0x00367713)⟩,
   ⟨0xcaade, (.ordinary, 0x04000793)⟩,
   ⟨0xcaae2, (.compressed, 0x4689)⟩,
   ⟨0xcaae4, (.ordinary, 0x410787bb)⟩,
   ⟨0xcaae8, (.compressed, 0x99e1)⟩]

def unalignedR3Test : List Row :=
  [⟨0xcaaee, (.compressed, 0x468d)⟩]

def unalignedR1Test : List Row :=
  [⟨0xcaaf4, (.compressed, 0x4685)⟩]

def unalignedR1Load : List Row :=
  [⟨0xcaafe, (.compressed, 0x167d)⟩,
   ⟨0xcab00, (.compressed, 0x6198)⟩,
   ⟨0xcab02, (.compressed, 0x6594)⟩]

def unalignedR3Prep : List Row :=
  [⟨0xcab14, (.ordinary, 0x0005be03)⟩,
   ⟨0xcab18, (.ordinary, 0x0085b803)⟩,
   ⟨0xcab1c, (.compressed, 0x88ae)⟩,
   ⟨0xcab1e, (.compressed, 0x0605)⟩,
   ⟨0xcab20, (.ordinary, 0xff050593)⟩]

def unalignedR2Prep : List Row :=
  [⟨0xcab9a, (.ordinary, 0x0005b803)⟩,
   ⟨0xcab9e, (.compressed, 0x6598)⟩,
   ⟨0xcaba0, (.ordinary, 0xff858893)⟩,
   ⟨0xcaba4, (.compressed, 0x8eaa)⟩,
   ⟨0xcaba6, (.ordinary, 0xfe850593)⟩,
   ⟨0xcabaa, (.compressed, 0x0609)⟩]

def unalignedR1Prep : List Row :=
  [⟨0xcabae, (.ordinary, 0x01058893)⟩,
   ⟨0xcabb2, (.compressed, 0x85aa)⟩]

def unalignedR0Prep : List Row :=
  [⟨0xcabb6, (.compressed, 0x6194)⟩,
   ⟨0xcabb8, (.ordinary, 0x0085be03)⟩,
   ⟨0xcabbc, (.ordinary, 0x00858893)⟩,
   ⟨0xcabc0, (.compressed, 0x8eaa)⟩,
   ⟨0xcabc2, (.ordinary, 0xff850593)⟩]

private def unalignedEntryPCs : List Word :=
  (unalignedSetup ++ unalignedR3Test ++ unalignedR1Test ++ unalignedR1Load ++
    unalignedR3Prep ++ unalignedR2Prep ++ unalignedR1Prep ++ unalignedR0Prep).map Row.pc ++
      [0xcaaea, 0xcaaf0, 0xcaaf6, 0xcaafa, 0xcab04, 0xcab24, 0xcabac, 0xcabb4, 0xcabc6] ++
      unalignedSingle.map Row.pc ++ [0xcab98]

def UnalignedWordcopyPC (s : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  s.integer.pc ∈ unalignedEntryPCs ∨ WithLast UnalignedBody unalignedLast s

private theorem unalignedSetupCovers (s : NoCompiler.ISA.RV64.Mixed.State)
    (h : s.integer.pc ∈ unalignedSetup.map Row.pc) : UnalignedWordcopyPC s := by
  exact .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])

private theorem unalignedR3TestCovers (s : NoCompiler.ISA.RV64.Mixed.State)
    (h : s.integer.pc ∈ unalignedR3Test.map Row.pc) : UnalignedWordcopyPC s := by
  exact .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])

private theorem unalignedR1TestCovers (s : NoCompiler.ISA.RV64.Mixed.State)
    (h : s.integer.pc ∈ unalignedR1Test.map Row.pc) : UnalignedWordcopyPC s := by
  exact .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])

theorem unaligned_entry_route {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {words : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaace) (live : s.integer.exit = none)
    (count : s.integer.reg 12 = BitVec.ofNat 64 words) (positive : 0 < words) (finite : words < 2^64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) UnalignedWordcopyPC s t) :
    ∃ u, u.integer.pc = ([0xcabb6, 0xcaafe, 0xcab9a, 0xcab14] : List Word)[words % 4]! ∧
      u.integer.exit = none ∧ u.integer.reg 10 = s.integer.reg 10 ∧
      u.integer.reg 12 = s.integer.reg 12 ∧ u.integer.mem = s.integer.mem ∧
      Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) UnalignedWordcopyPC u t := by
  have check : checked img.fetch 0xcaaea unalignedSetup = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨a, aPc, prep, tail⟩ := replay_region check entry (by decide +kernel) unalignedSetupCovers run
  let expr : Tm := .rop .and (.var 12) (.lit 3)
  obtain ⟨out, aLive, aMem⟩ := observe_reg_only
    (values := [(10, .var 10), (12, .var 12), (13, .lit 2), (14, expr)])
    check entry live (by decide +kernel) (by decide +kernel) prep
  have a0 := out 10 (.var 10) (by simp)
  have a2 := out 12 (.var 12) (by simp)
  have a3 : a.integer.reg 13 = 2 := out 13 (.lit 2) (by simp)
  have a4 := out 14 expr (by simp)
  change a.integer.reg 14 = s.integer.reg 12 &&& 3 at a4
  have low : s.integer.reg 12 &&& 3 = BitVec.ofNat 64 (words % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite]
    change words &&& 3 = (words % 4) % 2^64
    rw [show (3 : Nat) = 2^2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [low] at a4
  obtain ⟨b, step, rest⟩ := take_region_step tail (.inl (by rw [aPc]; decide +kernel))
  have bEq := branch_step (raw := (.ordinary, 0x0ad70863)) (op := .beq) (r := 14) (q := 13)
    (off := 176) image aPc (by decide +kernel) (by decide) (by decide) step
  by_cases r2 : words % 4 = 2
  · refine ⟨b, ?_, ?_, ?_, ?_, ?_, rest⟩
    · rw [bEq, State.setPc, a4, a3, r2]
      rfl
    · rw [bEq, State.setPc_exit]; exact aLive
    · rw [bEq, State.setPc_reg]; exact a0
    · rw [bEq, State.setPc_reg]; exact a2
    · rw [bEq, State.setPc_mem]; exact aMem
  have remLt := Nat.mod_lt words (by decide : 0 < 4)
  have bPc : b.integer.pc = 0xcaaee := by
    rw [bEq, State.setPc, a4, a3]
    have ne : BitVec.ofNat 64 (words % 4) ≠ (2 : Word) := by
      intro same
      have e := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      exact r2 e
    simp only [evalBr, beq_iff_eq]
    rw [if_neg ne]
    rfl
  have bLive : b.integer.exit = none := by rw [bEq, State.setPc_exit]; exact aLive
  have check3 : checked img.fetch 0xcaaf0 unalignedR3Test = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨c, cPc, ready3, rest3⟩ := replay_region check3 bPc (by decide +kernel) unalignedR3TestCovers rest
  obtain ⟨out3, cLive, cMem⟩ := observe_reg_only
    (values := [(10, .var 10), (12, .var 12), (13, .lit 3), (14, .var 14)]) check3 bPc bLive
    (by decide +kernel) (by decide +kernel) ready3
  have c0 : c.integer.reg 10 = s.integer.reg 10 := by
    rw [out3 10 (.var 10) (by simp)]
    change b.integer.reg 10 = _
    rw [bEq, State.setPc_reg]
    exact a0
  have c2 : c.integer.reg 12 = s.integer.reg 12 := by
    rw [out3 12 (.var 12) (by simp)]
    change b.integer.reg 12 = _
    rw [bEq, State.setPc_reg]
    exact a2
  have c3 : c.integer.reg 13 = 3 := out3 13 (.lit 3) (by simp)
  have c4 : c.integer.reg 14 = BitVec.ofNat 64 (words % 4) := by
    rw [out3 14 (.var 14) (by simp)]
    change b.integer.reg 14 = _
    rw [bEq, State.setPc_reg]
    exact a4
  have cM : c.integer.mem = s.integer.mem := by rw [cMem, bEq, State.setPc_mem]; exact aMem
  obtain ⟨d, step3, restD⟩ := take_region_step rest3 (.inl (by rw [cPc]; decide +kernel))
  have dEq := branch_step (raw := (.ordinary, 0x02d70263)) (op := .beq) (r := 14) (q := 13)
    (off := 36) image cPc (by decide +kernel) (by decide) (by decide) step3
  by_cases r3 : words % 4 = 3
  · refine ⟨d, ?_, ?_, ?_, ?_, ?_, restD⟩
    · rw [dEq, State.setPc, c4, c3, r3]
      rfl
    · rw [dEq, State.setPc_exit]; exact cLive
    · rw [dEq, State.setPc_reg]; exact c0
    · rw [dEq, State.setPc_reg]; exact c2
    · rw [dEq, State.setPc_mem]; exact cM
  have dPc : d.integer.pc = 0xcaaf4 := by
    rw [dEq, State.setPc, c4, c3]
    have ne : BitVec.ofNat 64 (words % 4) ≠ (3 : Word) := by
      intro same
      have e := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      exact r3 e
    simp only [evalBr, beq_iff_eq]
    rw [if_neg ne]
    rfl
  have dLive : d.integer.exit = none := by rw [dEq, State.setPc_exit]; exact cLive
  have check1 : checked img.fetch 0xcaaf6 unalignedR1Test = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨e, ePc, ready1, rest1⟩ := replay_region check1 dPc (by decide +kernel) unalignedR1TestCovers restD
  obtain ⟨out1, eLive, eMem⟩ := observe_reg_only
    (values := [(10, .var 10), (12, .var 12), (13, .lit 1), (14, .var 14)]) check1 dPc dLive
    (by decide +kernel) (by decide +kernel) ready1
  have e0 : e.integer.reg 10 = s.integer.reg 10 := by
    rw [out1 10 (.var 10) (by simp)]
    change d.integer.reg 10 = _
    rw [dEq, State.setPc_reg]
    exact c0
  have e2 : e.integer.reg 12 = s.integer.reg 12 := by
    rw [out1 12 (.var 12) (by simp)]
    change d.integer.reg 12 = _
    rw [dEq, State.setPc_reg]
    exact c2
  have e3 : e.integer.reg 13 = 1 := out1 13 (.lit 1) (by simp)
  have e4 : e.integer.reg 14 = BitVec.ofNat 64 (words % 4) := by
    rw [out1 14 (.var 14) (by simp)]
    change d.integer.reg 14 = _
    rw [dEq, State.setPc_reg]
    exact c4
  have eM : e.integer.mem = s.integer.mem := by rw [eMem, dEq, State.setPc_mem]; exact cM
  obtain ⟨f, step1, restF⟩ := take_region_step rest1 (.inl (by rw [ePc]; decide +kernel))
  have fEq := branch_step (raw := (.ordinary, 0x00d70463)) (op := .beq) (r := 14) (q := 13)
    (off := 8) image ePc (by decide +kernel) (by decide) (by decide) step1
  by_cases r1 : words % 4 = 1
  · refine ⟨f, ?_, ?_, ?_, ?_, ?_, restF⟩
    · rw [fEq, State.setPc, e4, e3, r1]
      rfl
    · rw [fEq, State.setPc_exit]; exact eLive
    · rw [fEq, State.setPc_reg]; exact e0
    · rw [fEq, State.setPc_reg]; exact e2
    · rw [fEq, State.setPc_mem]; exact eM
  have r0 : words % 4 = 0 := by omega
  have fPc : f.integer.pc = 0xcaafa := by
    rw [fEq, State.setPc, e4, e3, r0]
    rfl
  obtain ⟨g, step0, restG⟩ := take_region_step restF (.inl (by rw [fPc]; decide +kernel))
  have gEq := branch_step (raw := (.compressed, 0xee55)) (op := .bne) (r := 12) (q := 0)
    (off := 188) image fPc (by decide +kernel) (by decide) (by decide) step0
  have nonzero : BitVec.ofNat 64 words ≠ (0 : Word) := by
    intro same
    have e := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite] at e
    change words = 0 at e
    omega
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, restG⟩
  · rw [gEq, State.setPc, fEq, State.setPc_reg, e2, count, r0]
    simp only [evalBr, State.reg_zero, bne_iff_ne.mpr nonzero, ite_true]
    rfl
  · rw [gEq, State.setPc_exit, fEq, State.setPc_exit]; exact eLive
  · rw [gEq, State.setPc_reg, fEq, State.setPc_reg]; exact e0
  · rw [gEq, State.setPc_reg, fEq, State.setPc_reg]; exact e2
  · rw [gEq, State.setPc_mem, fEq, State.setPc_mem]; exact eM

private theorem unaligned_exit {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcab98)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) UnalignedWordcopyPC s t) :
    t.integer.pc = 0xcab12 ∧ t.integer.mem = s.integer.mem := by
  obtain ⟨next, step, rest⟩ := take_region_step run (.inl (by rw [entry]; decide +kernel))
  have taken := direct_jump (word := 0xbfad) (off := -134) (to := 0xcab12)
    image entry (by decide +kernel) (by decide) (by decide) (by decide) (by decide) step
  have pc : next.integer.pc = 0xcab12 := by rw [taken]; rfl
  have done := ended_run rest (show ¬ UnalignedWordcopyPC next by
    unfold UnalignedWordcopyPC WithLast UnalignedBody
    rw [pc]
    decide +kernel)
  rw [done]
  exact ⟨pc, by rw [taken, State.setPc_mem]⟩

private theorem unaligned_prepared {shape : BurstSpan} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {dst : Word} {words block : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (site : shape ∈ unalignedResidues) (pc : s.integer.pc = first shape.rows shape.stop)
    (live : s.integer.exit = none)
    (cursor : s.integer.reg shape.firstReg = s.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start)
    (dstPin : s.integer.reg shape.firstReg = dst) (size : shape.finish - shape.start + 8 = 8*block)
    (count : s.integer.reg 12 = BitVec.ofNat 64 (words - block + 4))
    (groups : 4 ∣ words - block) (fits : block ≤ words) (finite : 8*words < 2^64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) UnalignedWordcopyPC s t) :
    t.integer.pc = 0xcab12 ∧ ∀ x, 8*words ≤ (x - dst).toNat → t.integer.mem x = s.integer.mem x := by
  obtain ⟨u, body, rest⟩ := split_run (D := WithLast UnalignedBody unalignedLast)
    (fun _ => Or.inr) run
  have total : shape.finish - shape.start + 8*(words-block) + 8 = 8*words := by omega
  obtain ⟨atExit, frame⟩ := unaligned_residue_complete image site pc live cursor count groups
    (by rwa [total]) body
  obtain ⟨atReturn, exitFrame⟩ := unaligned_exit image atExit rest
  refine ⟨atReturn, ?_⟩
  intro x away
  rw [exitFrame]
  apply frame
  rwa [total, dstPin]

private theorem unaligned_one_small {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcab06) (live : s.integer.exit = none)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) UnalignedWordcopyPC s t) :
    t.integer.pc = 0xcab12 ∧ ∀ x, 8 ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcab12 unalignedSingle = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨u, atExit, copy, rest⟩ := replay_region check entry (by decide +kernel)
    (fun y h => .inl (by unfold unalignedEntryPCs; simp only [List.mem_append, h, true_or, or_true]))
    run
  have done := ended_run rest (show ¬ UnalignedWordcopyPC u by
    unfold UnalignedWordcopyPC WithLast UnalignedBody
    rw [atExit]
    decide +kernel)
  obtain ⟨_, _, _, frame⟩ := last_word_frame (rows := unalignedSingle) (stop := 0xcab12)
    (by unfold lastWordSites; simp) image entry live copy
  rw [done]
  exact ⟨atExit, frame⟩

/-- All four residue branches of the actual unaligned-source word-copy
helper end at its return and write only to the requested destination. -/
theorem unaligned_wordcopy_frame {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {words : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaace) (live : s.integer.exit = none)
    (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) UnalignedWordcopyPC s t) :
    t.integer.pc = 0xcab12 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨u, route, uLive, u0, u2, uMem, rest⟩ :=
    unaligned_entry_route image entry live count positive (by omega) run
  have rem := Nat.mod_lt words (by decide : 0 < 4)
  have cases : words % 4 = 0 ∨ words % 4 = 1 ∨ words % 4 = 2 ∨ words % 4 = 3 := by omega
  rcases cases with r0 | r1 | r2 | r3
  · have uPc : u.integer.pc = 0xcabb6 := by simpa [r0] using route
    have check : checked img.fetch 0xcabc6 unalignedR0Prep = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨v, vPc, prep, tail⟩ := replay_region check uPc (by decide +kernel)
      (fun _ h => .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])) rest
    let base : Tm := .rop .add (.var 10) (.lit (-8))
    let adjusted : Tm := .var 12
    obtain ⟨out, vLive, vMem⟩ := observe_reg_only
      (values := [(10, .var 10), (11, base), (12, adjusted), (29, .var 10)])
      check uPc uLive (by decide +kernel) (by decide +kernel) prep
    have v0 : v.integer.reg 10 = s.integer.reg 10 := (out 10 (.var 10) (by simp)).trans u0
    have v11 := out 11 base (by simp)
    change v.integer.reg 11 = u.integer.reg 10 + (-8 : Word) at v11
    rw [u0] at v11
    have v2 := out 12 adjusted (by simp)
    change v.integer.reg 12 = u.integer.reg 12 at v2
    rw [u2, count] at v2
    have advance : v.integer.reg 12 = BitVec.ofNat 64 (words - 4 + 4) := by
      have n : words - 4 + 4 = words := by omega
      rwa [n]
    have v29 : v.integer.reg 29 = s.integer.reg 10 := (out 29 (.var 10) (by simp)).trans u0
    obtain ⟨y, jump, body⟩ := take_region_step tail (.inl (by rw [vPc]; decide +kernel))
    have jumped := direct_jump (word := 0xbf9d) (off := -138) (to := 0xcab3c)
      image vPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    let shape := unalignedResidues[1]
    have shapeIn : shape ∈ unalignedResidues := List.getElem_mem (by decide)
    have cursor : y.integer.reg shape.firstReg = y.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start := by
      change y.integer.reg 29 = y.integer.reg 11 + 8
      rw [jumped, State.setPc_reg, State.setPc_reg, v29, v11]
      bv_omega
    have dstPin : y.integer.reg shape.firstReg = s.integer.reg 10 := by
      change y.integer.reg 29 = s.integer.reg 10
      rw [jumped, State.setPc_reg, v29]
    have groups : 4 ∣ words - 4 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨endPc, frame⟩ := unaligned_prepared (block := 4) image shapeIn
      (by rw [jumped]; rfl) (by rw [jumped, State.setPc_exit]; exact vLive) cursor dstPin
      (by decide +kernel) (by rw [jumped, State.setPc_reg]; exact advance) groups (by omega) finite body
    refine ⟨endPc, ?_⟩
    intro x outside
    rw [frame x outside, jumped, State.setPc_mem, vMem, uMem]
  · have uPc : u.integer.pc = 0xcaafe := by simpa [r1] using route
    have load : checked img.fetch 0xcab04 unalignedR1Load = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨a, aPc, loads, tail⟩ := replay_region load uPc (by decide +kernel)
      (fun _ h => .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])) rest
    let dec : Tm := .rop .add (.var 12) (.lit (-1))
    obtain ⟨out, aLive, aMem⟩ := observe_reg_only (values := [(10, .var 10), (12, dec)])
      load uPc uLive (by decide +kernel) (by decide +kernel) loads
    have a0 : a.integer.reg 10 = s.integer.reg 10 := (out 10 (.var 10) (by simp)).trans u0
    have a2 := out 12 dec (by simp)
    change a.integer.reg 12 = u.integer.reg 12 + (-1 : Word) at a2
    rw [← BitVec.sub_eq_add_neg] at a2
    rw [u2, count] at a2
    have remCount : a.integer.reg 12 = BitVec.ofNat 64 (words - 1) :=
      a2.trans (BitVec.ofNat_sub_ofNat_of_le (w := 64) words 1 (by decide) (by omega))
    obtain ⟨next, step, path⟩ := take_region_step tail (.inl (by rw [aPc]; decide +kernel))
    have branched := branch_step (raw := (.compressed, 0xe64d)) (op := .bne) (r := 12) (q := 0)
      (off := 170) image aPc (by decide +kernel) (by decide) (by decide) step
    have nextLive : next.integer.exit = none := by rw [branched, State.setPc_exit]; exact aLive
    have nextDst : next.integer.reg 10 = s.integer.reg 10 := by rw [branched, State.setPc_reg]; exact a0
    have nextMem : next.integer.mem = s.integer.mem := by rw [branched, State.setPc_mem, aMem, uMem]
    by_cases small : words = 1
    · have nextPc : next.integer.pc = 0xcab06 := by rw [branched, State.setPc, remCount, small]; rfl
      obtain ⟨endPc, frame⟩ := unaligned_one_small image nextPc nextLive path
      refine ⟨endPc, ?_⟩
      intro x outside
      rw [frame x (by rw [nextDst]; simpa [small] using outside), nextMem]
    have nonzero : BitVec.ofNat 64 (words - 1) ≠ (0 : Word) := by
      intro zero
      have eq := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
      change words - 1 = 0 at eq
      omega
    have nextPc : next.integer.pc = 0xcabae := by
      rw [branched, State.setPc, remCount]
      simp only [evalBr, State.reg_zero, bne_iff_ne.mpr nonzero, ite_true]
      rfl
    have nextCount : next.integer.reg 12 = BitVec.ofNat 64 (words - 1) := by
      rw [branched, State.setPc_reg]; exact remCount

    have check : checked img.fetch 0xcabb4 unalignedR1Prep = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨v, vPc, prep, tail⟩ := replay_region check nextPc (by decide +kernel)
      (fun _ h => .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])) path
    let base : Tm := .var 10
    let adjusted : Tm := .var 12
    obtain ⟨out, vLive, vMem⟩ := observe_reg_only
      (values := [(10, .var 10), (11, base), (12, adjusted)])
      check nextPc nextLive (by decide +kernel) (by decide +kernel) prep
    have v0 : v.integer.reg 10 = s.integer.reg 10 := (out 10 (.var 10) (by simp)).trans nextDst
    have v11 := out 11 base (by simp)
    change v.integer.reg 11 = next.integer.reg 10 at v11
    rw [nextDst] at v11
    have v2 := out 12 adjusted (by simp)
    change v.integer.reg 12 = next.integer.reg 12 at v2
    rw [nextCount] at v2
    have advance : v.integer.reg 12 = BitVec.ofNat 64 (words - 5 + 4) := by
      have n : words - 5 + 4 = words - 1 := by omega
      rwa [n]
    obtain ⟨y, jump, body⟩ := take_region_step tail (.inl (by rw [vPc]; decide +kernel))
    have jumped := direct_jump (word := 0xbf8d) (off := -142) (to := 0xcab26)
      image vPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    let shape := unalignedResidues[0]
    have shapeIn : shape ∈ unalignedResidues := List.getElem_mem (by decide)
    have cursor : y.integer.reg shape.firstReg = y.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start := by
      change y.integer.reg 10 = y.integer.reg 11 + 0
      rw [jumped, State.setPc_reg, State.setPc_reg, v0, v11]
      bv_omega
    have dstPin : y.integer.reg shape.firstReg = s.integer.reg 10 := by
      change y.integer.reg 10 = s.integer.reg 10
      rw [jumped, State.setPc_reg, v0]
    have groups : 4 ∣ words - 5 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨endPc, frame⟩ := unaligned_prepared (block := 5) image shapeIn
      (by rw [jumped]; rfl) (by rw [jumped, State.setPc_exit]; exact vLive) cursor dstPin
      (by decide +kernel) (by rw [jumped, State.setPc_reg]; exact advance) groups (by omega) finite body
    refine ⟨endPc, ?_⟩
    intro x outside
    rw [frame x outside, jumped, State.setPc_mem, vMem, nextMem]
  · have uPc : u.integer.pc = 0xcab9a := by simpa [r2] using route
    have check : checked img.fetch 0xcabac unalignedR2Prep = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨v, vPc, prep, tail⟩ := replay_region check uPc (by decide +kernel)
      (fun _ h => .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])) rest
    let base : Tm := .rop .add (.var 10) (.lit (-24))
    let adjusted : Tm := .rop .add (.var 12) (.lit 2)
    obtain ⟨out, vLive, vMem⟩ := observe_reg_only
      (values := [(10, .var 10), (11, base), (12, adjusted), (29, .var 10)])
      check uPc uLive (by decide +kernel) (by decide +kernel) prep
    have v0 : v.integer.reg 10 = s.integer.reg 10 := (out 10 (.var 10) (by simp)).trans u0
    have v11 := out 11 base (by simp)
    change v.integer.reg 11 = u.integer.reg 10 + (-24 : Word) at v11
    rw [u0] at v11
    have v2 := out 12 adjusted (by simp)
    change v.integer.reg 12 = u.integer.reg 12 + 2 at v2
    rw [u2, count] at v2
    have advance : v.integer.reg 12 = BitVec.ofNat 64 (words - 2 + 4) := by
      have n : words - 2 + 4 = words + 2 := by omega
      rw [n, BitVec.ofNat_add]
      exact v2
    have v29 : v.integer.reg 29 = s.integer.reg 10 := (out 29 (.var 10) (by simp)).trans u0
    obtain ⟨y, jump, body⟩ := take_region_step tail (.inl (by rw [vPc]; decide +kernel))
    have jumped := direct_jump (word := 0xbf7d) (off := -66) (to := 0xcab6a)
      image vPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    let shape := unalignedResidues[3]
    have shapeIn : shape ∈ unalignedResidues := List.getElem_mem (by decide)
    have cursor : y.integer.reg shape.firstReg = y.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start := by
      change y.integer.reg 29 = y.integer.reg 11 + 24
      rw [jumped, State.setPc_reg, State.setPc_reg, v29, v11]
      bv_omega
    have dstPin : y.integer.reg shape.firstReg = s.integer.reg 10 := by
      change y.integer.reg 29 = s.integer.reg 10
      rw [jumped, State.setPc_reg, v29]
    have groups : 4 ∣ words - 2 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨endPc, frame⟩ := unaligned_prepared (block := 2) image shapeIn
      (by rw [jumped]; rfl) (by rw [jumped, State.setPc_exit]; exact vLive) cursor dstPin
      (by decide +kernel) (by rw [jumped, State.setPc_reg]; exact advance) groups (by omega) finite body
    refine ⟨endPc, ?_⟩
    intro x outside
    rw [frame x outside, jumped, State.setPc_mem, vMem, uMem]
  · have uPc : u.integer.pc = 0xcab14 := by simpa [r3] using route
    have check : checked img.fetch 0xcab24 unalignedR3Prep = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨v, vPc, prep, tail⟩ := replay_region check uPc (by decide +kernel)
      (fun _ h => .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])) rest
    let base : Tm := .rop .add (.var 10) (.lit (-16))
    let adjusted : Tm := .rop .add (.var 12) (.lit 1)
    obtain ⟨out, vLive, vMem⟩ := observe_reg_only
      (values := [(10, .var 10), (11, base), (12, adjusted)])
      check uPc uLive (by decide +kernel) (by decide +kernel) prep
    have v0 : v.integer.reg 10 = s.integer.reg 10 := (out 10 (.var 10) (by simp)).trans u0
    have v11 := out 11 base (by simp)
    change v.integer.reg 11 = u.integer.reg 10 + (-16 : Word) at v11
    rw [u0] at v11
    have v2 := out 12 adjusted (by simp)
    change v.integer.reg 12 = u.integer.reg 12 + 1 at v2
    rw [u2, count] at v2
    have advance : v.integer.reg 12 = BitVec.ofNat 64 (words - 3 + 4) := by
      have n : words - 3 + 4 = words + 1 := by omega
      rw [n, BitVec.ofNat_add]
      exact v2
    obtain ⟨y, jump, body⟩ := take_region_step tail (.inl (by rw [vPc]; decide +kernel))
    have jumped := direct_jump (word := 0xa03d) (off := 46) (to := 0xcab52)
      image vPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    let shape := unalignedResidues[2]
    have shapeIn : shape ∈ unalignedResidues := List.getElem_mem (by decide)
    have cursor : y.integer.reg shape.firstReg = y.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start := by
      change y.integer.reg 10 = y.integer.reg 11 + 16
      rw [jumped, State.setPc_reg, State.setPc_reg, v0, v11]
      bv_omega
    have dstPin : y.integer.reg shape.firstReg = s.integer.reg 10 := by
      change y.integer.reg 10 = s.integer.reg 10
      rw [jumped, State.setPc_reg, v0]
    have groups : 4 ∣ words - 3 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨endPc, frame⟩ := unaligned_prepared (block := 3) image shapeIn
      (by rw [jumped]; rfl) (by rw [jumped, State.setPc_exit]; exact vLive) cursor dstPin
      (by decide +kernel) (by rw [jumped, State.setPc_reg]; exact advance) groups (by omega) finite body
    refine ⟨endPc, ?_⟩
    intro x outside
    rw [frame x outside, jumped, State.setPc_mem, vMem, uMem]

private theorem alignedWordcopySupported (s : NoCompiler.ISA.RV64.Mixed.State)
    (inside : AlignedWordcopyPC s) : MemcpyPC s.integer.pc := by
  rcases inside with setup | dispatch | (small | body) | ⟨route, site, selected⟩
  · have h : ((alignedDispatch ++ alignedLookup).map Row.pc).all isMemcpyPC = true := by decide +kernel
    exact isMemcpyPC_sound (List.all_eq_true.mp h _ setup)
  · rw [dispatch]
    exact isMemcpyPC_sound (by decide +kernel)
  · have h : alignedSmallPCs.all isMemcpyPC = true := by decide +kernel
    exact isMemcpyPC_sound (List.all_eq_true.mp h _ small)
  · exact alignedWithLastSupported s body
  · exact alignedSelectedSupported site s selected

private theorem unalignedWordcopySupported (s : NoCompiler.ISA.RV64.Mixed.State)
    (inside : UnalignedWordcopyPC s) : MemcpyPC s.integer.pc := by
  rcases inside with entry | body | final
  · have h : unalignedEntryPCs.all isMemcpyPC = true := by decide +kernel
    exact isMemcpyPC_sound (List.all_eq_true.mp h _ entry)
  · exact unalignedSupported s body
  · have h : (unalignedLast.map Row.pc).all isMemcpyPC = true := by decide +kernel
    exact isMemcpyPC_sound (List.all_eq_true.mp h _ final)

/-- Complete forward word-copy bodies in the Linux semantics. The terminal
PC is the machine's real return instruction for the selected helper. -/
theorem wordcopy_process_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {words : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (live : s.cpu.integer.exit = none)
    (count : s.cpu.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (within : 8 * words < 2 ^ 64)
    (run : (s.cpu.integer.pc = 0xca9e8 ∧
      (∀ j < 32, s.cpu.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
        (Person.Program.Original.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0) ∧
      Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
        (fun c => AlignedWordcopyPC c.cpu) s t) ∨
      (s.cpu.integer.pc = 0xcaace ∧
        Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
          (fun c => UnalignedWordcopyPC c.cpu) s t)) :
    (t.cpu.integer.pc = 0xcaa66 ∨ t.cpu.integer.pc = 0xcab12) ∧
    ∀ x, 8 * words ≤ (x - s.cpu.integer.reg 10).toNat →
      t.cpu.integer.mem x = s.cpu.integer.mem x := by
  rcases run with ⟨entry, table, run⟩ | ⟨entry, run⟩
  · obtain ⟨pc, frame⟩ := aligned_wordcopy_frame image entry live count positive within table
      (memcpy_process_run image alignedWordcopySupported run)
    exact ⟨Or.inl pc, frame⟩
  · obtain ⟨pc, frame⟩ := unaligned_wordcopy_frame image entry live count positive within
      (memcpy_process_run image unalignedWordcopySupported run)
    exact ⟨Or.inr pc, frame⟩

def helperPCs : List Word :=
  (alignedDispatch ++ alignedLookup ++ alignedBurst ++ alignedCarry ++ alignedLast).map Row.pc ++
  alignedSmallPCs ++ [0xca9fc, 0xcaa4c, 0xcaa62] ++
  alignedEntries.flatMap (fun r => r.stop :: r.rows.map Row.pc) ++
  unalignedEntryPCs ++ (unalignedBurst ++ unalignedLast).map Row.pc ++ [0xcab8a]

theorem alignedInsideHelper {s : NoCompiler.ISA.RV64.Mixed.State}
    (inside : AlignedWordcopyPC s) : s.integer.pc ∈ helperPCs := by
  have body (h : WithLast AlignedBody alignedLast s) : s.integer.pc ∈ helperPCs := by
    rcases h with (burst | loop | carry | jump) | last
    · simp only [helperPCs, List.map_append, List.mem_append, burst, true_or, or_true]
    · rw [loop]; decide +kernel
    · simp only [helperPCs, List.map_append, List.mem_append, carry, true_or, or_true]
    · rw [jump]; decide +kernel
    · simp only [helperPCs, List.map_append, List.mem_append, last, true_or, or_true]
  rcases inside with starts | dispatch | (small | inBody) | ⟨route, site, prep | jump | inBody⟩
  · simp only [List.map_append, List.mem_append] at starts
    rcases starts with a | b
    · simp only [helperPCs, List.map_append, List.mem_append, a, true_or, or_true]
    · simp only [helperPCs, List.map_append, List.mem_append, b, true_or, or_true]
  · rw [dispatch]; decide +kernel
  · simp only [helperPCs, List.mem_append, small, or_true, true_or]
  · exact body inBody
  · have h := List.mem_flatMap.mpr (show ∃ r ∈ alignedEntries,
        s.integer.pc ∈ r.stop :: r.rows.map Row.pc from ⟨route, site, .tail _ prep⟩)
    simp only [helperPCs, List.mem_append, h, or_true, true_or]
  · have h := List.mem_flatMap.mpr (show ∃ r ∈ alignedEntries,
        s.integer.pc ∈ r.stop :: r.rows.map Row.pc from ⟨route, site, jump.1 ▸ List.mem_cons_self⟩)
    simp only [helperPCs, List.mem_append, h, or_true, true_or]
  · exact body inBody

theorem unalignedInsideHelper {s : NoCompiler.ISA.RV64.Mixed.State}
    (inside : UnalignedWordcopyPC s) : s.integer.pc ∈ helperPCs := by
  rcases inside with entry | (burst | loop) | last
  · simp only [helperPCs, List.mem_append, entry, true_or, or_true]
  · simp only [helperPCs, List.map_append, List.mem_append, burst, true_or, or_true]
  · rw [loop]; decide +kernel
  · simp only [helperPCs, List.map_append, List.mem_append, last, true_or, or_true]

def retainedRegs : List Reg := [1, 2, 8, 9, 18, 19]

private noncomputable def checkRetained (pc : Word) : Bool :=
  match fetchG Person.Program.Original.getL 0x8341c pc with
  | some raw =>
    match NoCompiler.ISA.RV64.Mixed.decodeFetched raw with
    | some (.integer i) => retainedRegs.all (fun r => instrDst i != some r)
    | _ => false
  | none => false

private theorem retainedChecked : helperPCs.all checkRetained = true := by decide +kernel

private theorem helperRetains {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State} {r : Reg}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (reg : r ∈ retainedRegs)
    (inside : s.integer.pc ∈ helperPCs) (step : NoCompiler.ISA.RV64.Mixed.Step img P s t) :
    t.integer.reg r = s.integer.reg r := by
  have covered : helperPCs.all isMemcpyPC = true := by decide +kernel
  obtain ⟨raw, i, left, right, decode, _, _, _⟩ := Person.Program.Tensor.EvalFrame.memcpyStoreOperands
    (isMemcpyPC_sound (List.all_eq_true.mp covered _ inside))
  have localRead : fetchG Person.Program.Original.getL 0x8341c s.integer.pc = some raw := by
    simpa only [Person.Program.Original.fetchL] using left
  have check := List.all_eq_true.mp retainedChecked _ inside
  simp only [checkRetained, localRead, decode] at check
  have untouched := bne_iff_ne.mp (List.all_eq_true.mp check _ reg)
  have fetched := image.elim (fun eq => eq.symm ▸ left) (fun eq => eq.symm ▸ right)
  exact execInteger_reg_other (execInteger_of_bound fetched decode step) untouched

theorem wordcopy_keeps_regs {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State} {r : Reg}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (reg : r ∈ retainedRegs)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) AlignedWordcopyPC s t ∨
      Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) UnalignedWordcopyPC s t) :
    t.integer.reg r = s.integer.reg r := by
  rcases run with aligned | unaligned
  · induction aligned with
    | done => rfl
    | step active first _ ih => exact ih.trans (helperRetains image reg (alignedInsideHelper active) first)
  · induction unaligned with
    | done => rfl
    | step active first _ ih => exact ih.trans (helperRetains image reg (unalignedInsideHelper active) first)

end Person.Program.Runtime.Memcpy
