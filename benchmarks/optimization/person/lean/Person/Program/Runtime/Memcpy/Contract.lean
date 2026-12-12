import Person.Program.Runtime.Memcpy.Wordcopy
open NoCompiler.ISA.RV64.Rel

/-! # libc's `memcpy`: the call contract

`libc_memcpy_contract` / `libc_memcpy_frame` / `libc_memcpy_process_frame`: from `memcpy`'s entry
(`0xc9a28`) its body reaches the return at `0xc9ab0` with `sp` restored and memory unchanged outside
the write footprint, over the word-copy helpers (`Person.Program.Runtime.Memcpy.Wordcopy`). -/

namespace Person.Program.Runtime.Memcpy
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open NoCompiler.ISA.RV64.Rel.MixedBlock
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
open Person.Program.Tensor.EvalFrame (isMemcpyPC isMemcpyPC_sound MemcpyPC memcpy_process_run)

def memcpyPush : List Row :=
  [⟨0xc9a28, (.compressed, 0x7179)⟩,
   ⟨0xc9a2a, (.compressed, 0xf022)⟩,
   ⟨0xc9a2c, (.compressed, 0xe84a)⟩,
   ⟨0xc9a2e, (.compressed, 0xf406)⟩,
   ⟨0xc9a30, (.compressed, 0xec26)⟩,
   ⟨0xc9a32, (.compressed, 0xe44e)⟩,
   ⟨0xc9a34, (.compressed, 0x47bd)⟩,
   ⟨0xc9a36, (.compressed, 0x892a)⟩,
   ⟨0xc9a38, (.compressed, 0x872a)⟩,
   ⟨0xc9a3a, (.compressed, 0x842e)⟩]

def memcpyLeadCount : List Row :=
  [⟨0xc9a40, (.ordinary, 0x40a00533)⟩,
   ⟨0xc9a44, (.compressed, 0x891d)⟩,
   ⟨0xc9a46, (.ordinary, 0x40a604b3)⟩]

def memcpyLeadInit : List Row :=
  [⟨0xc9a4c, (.ordinary, 0x012509b3)⟩,
   ⟨0xc9a50, (.compressed, 0x87ae)⟩]

def memcpyLeadDone : List Row :=
  [⟨0xc9a62, (.ordinary, 0x00a58433)⟩]

def memcpyWordSetup : List Row :=
  [⟨0xc9a66, (.ordinary, 0x00747793)⟩,
   ⟨0xc9a6a, (.ordinary, 0x0034d613)⟩,
   ⟨0xc9a6e, (.compressed, 0x85a2)⟩,
   ⟨0xc9a70, (.compressed, 0x854e)⟩]

def memcpyNoLead : List Row :=
  [⟨0xc9ab8, (.compressed, 0x89ca)⟩]

def memcpyRestSetup : List Row :=
  [⟨0xc9a78, (.ordinary, 0xff84f713)⟩,
   ⟨0xc9a7c, (.compressed, 0x943a)⟩,
   ⟨0xc9a7e, (.ordinary, 0x0074f613)⟩,
   ⟨0xc9a82, (.compressed, 0x974e)⟩]

def memcpyTailPrep : List Row :=
  [⟨0xc9a84, (.compressed, 0x177d)⟩,
   ⟨0xc9a86, (.compressed, 0x87a2)⟩,
   ⟨0xc9a88, (.ordinary, 0x008605b3)⟩,
   ⟨0xc9a8c, (.compressed, 0x8f01)⟩]

def memcpyPop : List Row :=
  [⟨0xc9aa2, (.compressed, 0x70a2)⟩,
   ⟨0xc9aa4, (.compressed, 0x7402)⟩,
   ⟨0xc9aa6, (.compressed, 0x64e2)⟩,
   ⟨0xc9aa8, (.compressed, 0x69a2)⟩,
   ⟨0xc9aaa, (.compressed, 0x854a)⟩,
   ⟨0xc9aac, (.compressed, 0x6942)⟩,
   ⟨0xc9aae, (.compressed, 0x6145)⟩]

set_option maxHeartbeats 250000

private def pushedMem : Tm :=
  .st 8 (.st 8 (.st 8 (.st 8 (.st 8 (.mvar 0) (plus 2 (-16)) (.var 8))
    (plus 2 (-32)) (.var 18)) (plus 2 (-8)) (.var 63))
    (plus 2 (-24)) (.var 9)) (plus 2 (-40)) (.var 19)

private theorem pushed_link (s : State) :
    loadVal .ld (pushedMem.M (blockEnv s)) (s.reg 2 - 8) = s.reg 1 := by
  unfold loadVal read64
  let base := s.reg 2
  let m₁ := writeLE s.mem (base + (-16 : Word)) (s.reg 8).toNat 8
  let m₂ := writeLE m₁ (base + (-32 : Word)) (s.reg 18).toNat 8
  let m₃ := writeLE m₂ (base + (-8 : Word)) (s.reg 1).toNat 8
  let m₄ := writeLE m₃ (base + (-24 : Word)) (s.reg 9).toNat 8
  let m₅ := writeLE m₄ (base + (-40 : Word)) (s.reg 19).toNat 8
  change BitVec.ofNat 64 (readLE m₅ (base - 8) 8) = s.reg 1
  have zone40 : ∀ i < 8, 8 ≤ (base - 8 + BitVec.ofNat 64 i - (base + (-40 : Word))).toNat := by
    intro i hi
    have sum : base - 8 + BitVec.ofNat 64 i - (base + (-40 : Word)) =
        BitVec.ofNat 64 (32 + i) := by rw [BitVec.ofNat_add]; bv_omega
    rw [sum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have zone24 : ∀ i < 8, 8 ≤ (base - 8 + BitVec.ofNat 64 i - (base + (-24 : Word))).toNat := by
    intro i hi
    have sum : base - 8 + BitVec.ofNat 64 i - (base + (-24 : Word)) =
        BitVec.ofNat 64 (16 + i) := by rw [BitVec.ofNat_add]; bv_omega
    rw [sum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have atSlot : base - 8 = (base + (-8 : Word)) + BitVec.ofNat 64 0 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_zero]
  unfold m₅ m₄ m₃
  rw [readLE_writeLE_out _ _ _ _ zone40, readLE_writeLE_out _ _ _ _ zone24, atSlot,
    readLE_writeLE_in _ _ _ (by decide : 0 + 8 ≤ 8) (by decide)]
  simp only [Nat.pow_zero, Nat.div_one]
  rw [show (256 : Nat)^8 = 2^64 by decide]
  rw [Nat.mod_eq_of_lt (s.reg 1).isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private def memcpyPushPost (σ : Side) : Bool :=
  ([(2, plus 2 (-48)), (8, .var 11), (10, .var 10), (11, .var 11), (12, .var 12), (14, .var 10), (15, .lit 15), (18, .var 10)] :
      List (Reg × Tm)).all (fun (r, e) => Gen.get σ r.val == e) &&
  base σ.mem == .mvar 0 &&
  stores σ.mem == ([-40, -24, -8, -32, -16] : List Word).map (fun o => (plus 2 o, 8)) &&
  σ.mem == pushedMem

private theorem memcpy_push {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a28) (live : s.integer.exit = none)
    (run : RegionRun img P memcpyPush s t) :
    t.integer.reg 2 = s.integer.reg 2 - 48 ∧
    t.integer.reg 8 = s.integer.reg 11 ∧ t.integer.reg 10 = s.integer.reg 10 ∧
    t.integer.reg 11 = s.integer.reg 11 ∧ t.integer.reg 12 = s.integer.reg 12 ∧
    t.integer.reg 14 = s.integer.reg 10 ∧ t.integer.reg 15 = 15 ∧
    t.integer.reg 18 = s.integer.reg 10 ∧ t.integer.exit = none ∧
    (loadVal .ld t.integer.mem (s.integer.reg 2 - 8) = s.integer.reg 1) ∧
    ∀ x, 48 ≤ (x - (s.integer.reg 2 - 48)).toNat → t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xc9a3c memcpyPush = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨σ, valid, rep⟩ := observe (post := memcpyPushPost) check pc live
    (by decide +kernel) (by decide +kernel) run
  simp only [memcpyPushPost, Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨regs, root⟩, frame⟩, memory⟩ := valid
  have get (r : Reg) (term : Tm) (listed :
      (r, term) ∈ [(2, plus 2 (-48)), (8, .var 11), (10, .var 10), (11, .var 11), (12, .var 12), (14, .var 10),
        (15, .lit 15), (18, .var 10)]) : t.integer.reg r = term.W (blockEnv s.integer) :=
    regOut rep r (beq_iff_eq.mp (List.all_eq_true.mp regs _ listed))
  have stack := get 2 (plus 2 (-48)) (by decide)
  change t.integer.reg 2 = s.integer.reg 2 + (-48 : Word) at stack
  have sp : t.integer.reg 2 = s.integer.reg 2 - 48 := stack.trans (BitVec.sub_eq_add_neg _ _).symm
  refine ⟨sp, get 8 (.var 11) (by decide), get 10 (.var 10) (by decide),
    get 11 (.var 11) (by decide), get 12 (.var 12) (by decide),
    get 14 (.var 10) (by decide), get 15 (.lit 15) (by decide), get 18 (.var 10) (by decide), rep.2.1, ?_, ?_⟩
  · have bytes : t.integer.mem = σ.mem.M (blockEnv s.integer) := rep.2.2.2.2.1
    rw [bytes, memory]
    exact pushed_link s.integer
  intro x outside
  apply memOut rep root
  intro q active
  rw [frame] at active
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at active
  have slot (offset : Nat) (fit : offset + 8 ≤ 48) :
      8 ≤ (x - (s.integer.reg 2 - 48 + BitVec.ofNat 64 offset)).toNat :=
    limitWord fit (by decide) outside
  rcases active with rfl | rfl | rfl | rfl | rfl
  · change 8 ≤ (x - (s.integer.reg 2 + (-40 : Word))).toNat
    rw [show s.integer.reg 2 + (-40 : Word) = s.integer.reg 2 - 48 + BitVec.ofNat 64 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact slot 8 (by decide)
  · change 8 ≤ (x - (s.integer.reg 2 + (-24 : Word))).toNat
    rw [show s.integer.reg 2 + (-24 : Word) = s.integer.reg 2 - 48 + BitVec.ofNat 64 24 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact slot 24 (by decide)
  · change 8 ≤ (x - (s.integer.reg 2 + (-8 : Word))).toNat
    rw [show s.integer.reg 2 + (-8 : Word) = s.integer.reg 2 - 48 + BitVec.ofNat 64 40 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact slot 40 (by decide)
  · change 8 ≤ (x - (s.integer.reg 2 + (-32 : Word))).toNat
    rw [show s.integer.reg 2 + (-32 : Word) = s.integer.reg 2 - 48 + BitVec.ofNat 64 16 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact slot 16 (by decide)
  · change 8 ≤ (x - (s.integer.reg 2 + (-16 : Word))).toNat
    rw [show s.integer.reg 2 + (-16 : Word) = s.integer.reg 2 - 48 + BitVec.ofNat 64 32 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact slot 32 (by decide)

/-- All instructions in the real libc copy up to, but excluding, its
outer return. Both nested forward helpers are inside this region. -/
def MemcpyBodyPC (s : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  MemcpyPC s.integer.pc ∧ s.integer.pc ≠ 0xc9ab0

theorem supportsBody (s : NoCompiler.ISA.RV64.Mixed.State) (h : MemcpyBodyPC s) : MemcpyPC s.integer.pc := h.1

private theorem bodyCoversRows {rows : List Row}
    (check : (rows.map Row.pc).all (fun p => isMemcpyPC p && p != 0xc9ab0) = true)
    (s : NoCompiler.ISA.RV64.Mixed.State) (inside : s.integer.pc ∈ rows.map Row.pc) : MemcpyBodyPC s := by
  have h := List.all_eq_true.mp check _ inside
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨isMemcpyPC_sound h.1, h.2⟩

private theorem bodyAt {s : NoCompiler.ISA.RV64.Mixed.State} {pc : Word}
    (here : s.integer.pc = pc) (supported : isMemcpyPC pc = true) (notReturn : pc ≠ 0xc9ab0) :
    MemcpyBodyPC s := by
  unfold MemcpyBodyPC
  rw [here]
  exact ⟨isMemcpyPC_sound supported, notReturn⟩

private theorem memcpy_pop {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9aa2)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC s t) :
    t.integer.pc = 0xc9ab0 ∧ t.integer.reg 2 = s.integer.reg 2 + 48 ∧
      t.integer.reg 1 = loadVal .ld s.integer.mem (s.integer.reg 2 + 40) ∧
      t.integer.mem = s.integer.mem := by
  have check : checked img.fetch 0xc9ab0 memcpyPop = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨u, done, pop, rest⟩ := replay_region check pc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) run
  have active : s.integer.pc ∈ memcpyPop.map Row.pc := by rw [pc]; decide +kernel
  have live := live_at_start pop active
  let retValue : Tm := .ld .ld (.mvar 0) (plus 2 40)
  obtain ⟨out, _, mem⟩ := observe_reg_only (values := [(2, plus 2 48), (1, retValue)])
    check pc live (by decide +kernel) (by decide +kernel) pop
  have endEq := ended_run rest (show ¬ MemcpyBodyPC u by intro h; exact h.2 done)
  rw [endEq]
  exact ⟨done, out 2 (plus 2 48) (by decide), out 1 retValue (by decide), mem⟩

#print axioms memcpy_push
#print axioms memcpy_pop

private theorem inHelperBody {s : NoCompiler.ISA.RV64.Mixed.State} (h : s.integer.pc ∈ helperPCs) : MemcpyBodyPC s :=
  ⟨isMemcpyPC_sound (List.all_eq_true.mp (by decide +kernel : helperPCs.all isMemcpyPC = true) _ h),
    of_decide_eq_true (List.all_eq_true.mp
      (by decide +kernel : helperPCs.all (fun p => decide (p ≠ 0xc9ab0)) = true) _ h)⟩

theorem helper_return {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {link : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (here : s.integer.pc = 0xcaa66 ∨ s.integer.pc = 0xcab12 ∨ s.integer.pc = 0xc9ab0)
    (ra : s.integer.reg 1 = link)
    (linkOk : aligned link 2) (even : link &&& ~~~1 = link)
    (step : NoCompiler.ISA.RV64.Mixed.Step img P s t) :
    t.integer = s.integer.setPc link := by
  have old : Person.Program.Original.imgL.fetch s.integer.pc = some (.compressed, 0x8082) := by
    rw [Person.Program.Original.fetchL]
    rcases here with eq | eq | eq <;> rw [eq] <;> decide +kernel
  have zones : ¬ Person.ConvHot.Dc.mem s.integer.pc ∧ ¬ Person.ConvHot.Dq.mem s.integer.pc := by
    rcases here with eq | eq | eq <;> rw [eq] <;> decide
  have bound : img.fetch s.integer.pc = some (.compressed, 0x8082) := by
    rcases image with rfl | rfl
    · exact old
    · exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans old
  have decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched (.compressed, 0x8082) = some (.integer (.jalr 0 1 0)) := by decide
  have effect := execInteger_of_bound bound decoded step
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, ra, NoCompiler.ISA.RV64.Lowering.setReg_zero] at effect
  change (if aligned ((link + (0 : Word)) &&& ~~~1) 2
    then some (s.integer.setPc ((link + (0 : Word)) &&& ~~~1)) else none) = some t.integer at effect
  have zero : link + (0 : Word) = link := BitVec.add_zero _
  rw [zero, even, ite_eq_left linkOk] at effect
  exact (Option.some.inj effect).symm

private theorem copy_words_and_return {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {words : Nat} {link : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : (s.integer.pc = 0xca9e8 ∧
      ∀ j < 32, s.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
        (Person.Program.Original.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0) ∨
      s.integer.pc = 0xcaace)
    (ra : s.integer.reg 1 = link) (linkOk : aligned link 2) (even : link &&& ~~~1 = link)
    (live : s.integer.exit = none) (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (within : 8*words < 2^64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC s t) :
    ∃ u, u.integer.pc = link ∧ u.integer.exit = none ∧
      (∀ r ∈ retainedRegs, u.integer.reg r = s.integer.reg r) ∧
      (∀ x, 8*words ≤ (x - s.integer.reg 10).toNat → u.integer.mem x = s.integer.mem x) ∧
      Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC u t := by
  have copy : ∃ v,
      (v.integer.pc = 0xcaa66 ∨ v.integer.pc = 0xcab12) ∧
      (Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) AlignedWordcopyPC s v ∨
        Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) UnalignedWordcopyPC s v) ∧
      (∀ x, 8*words ≤ (x - s.integer.reg 10).toNat → v.integer.mem x = s.integer.mem x) ∧
      Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC v t := by
    rcases entry with ⟨pc, table⟩ | pc
    · obtain ⟨v, body, rest⟩ := split_run (D := AlignedWordcopyPC)
        (fun _ active => inHelperBody (alignedInsideHelper active)) run
      obtain ⟨atRet, frame⟩ := aligned_wordcopy_frame image pc live count positive within table body
      exact ⟨v, Or.inl atRet, Or.inl body, frame, rest⟩
    · obtain ⟨v, body, rest⟩ := split_run (D := UnalignedWordcopyPC)
        (fun _ active => inHelperBody (unalignedInsideHelper active)) run
      obtain ⟨atRet, frame⟩ := unaligned_wordcopy_frame image pc live count positive within body
      exact ⟨v, Or.inr atRet, Or.inr body, frame, rest⟩
  obtain ⟨v, atRet, body, frame, rest⟩ := copy
  have inside : MemcpyBodyPC v := by
    rcases atRet with pc | pc
    · exact bodyAt pc (by decide +kernel) (by decide)
    · exact bodyAt pc (by decide +kernel) (by decide)
  obtain ⟨u, returned, suffix⟩ := take_region_step rest inside
  have same := wordcopy_keeps_regs image (by decide : (1 : Reg) ∈ retainedRegs) body
  have ret := helper_return image (atRet.imp id Or.inl) (same.trans ra) linkOk even returned
  refine ⟨u, ?_, ?_, ?_, ?_, suffix⟩
  · rw [ret]; rfl
  · rw [ret, State.setPc_exit]
    cases returned with
    | exec _ _ alive _ _ => exact alive
  · intro r hr
    rw [ret, State.setPc_reg]
    exact wordcopy_keeps_regs image hr body
  · intro x outside
    rw [ret, State.setPc_mem]
    exact frame x outside

#print axioms copy_words_and_return

private theorem memcpy_sp_in_run {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {inside : NoCompiler.ISA.RV64.Mixed.State → Prop}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (covered : ∀ a, inside a → MemcpyPC a.integer.pc ∧
      a.integer.pc ≠ 0xc9a28 ∧ a.integer.pc ≠ 0xc9aae)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) inside s t) : t.integer.reg 2 = s.integer.reg 2 := by
  induction run with
  | done => rfl
  | step active first _ ih =>
    obtain ⟨here, before, after⟩ := covered _ active
    have stack := Person.Program.Tensor.EvalFrame.memcpy_step_sp image here first
    simp only [Person.Program.Tensor.EvalFrame.memcpySpDelta, before, after, ite_false, BitVec.add_zero] at stack
    exact ih.trans (stack.trans (BitVec.add_zero _))

private theorem memcpy_tail_finish {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {dst src : Word} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a84) (live : s.integer.exit = none)
    (dstReg : s.integer.reg 14 = dst) (srcReg : s.integer.reg 8 = src)
    (count : s.integer.reg 12 = BitVec.ofNat 64 n) (finite : n < 2^64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC s t) :
    t.integer.pc = 0xc9ab0 ∧ t.integer.reg 2 = s.integer.reg 2 + 48 ∧
      t.integer.reg 1 = loadVal .ld t.integer.mem (s.integer.reg 2 + 40) ∧
      (∀ x, n ≤ (x - dst).toNat → t.integer.mem x = s.integer.mem x) := by
  have pre : checked img.fetch 0xc9a8e memcpyTailPrep = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨a, aPc, setup, rest⟩ := replay_region pre pc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) run
  let bound : Tm := .rop .add (.var 8) (.var 12)
  let bias : Tm := .rop .add
    (.rop .add (.rop .mul (.lit (-1)) (.var 8)) (.var 14)) (.lit (-1))
  obtain ⟨out, _, mem⟩ := observe_reg_only
    (values := [(2, .var 2), (11, bound), (12, .var 12), (14, bias), (15, .var 8)])
    pre pc live (by decide +kernel) (by decide +kernel) setup
  have a2 : a.integer.reg 2 = s.integer.reg 2 := out 2 (.var 2) (by simp)
  have a11 : a.integer.reg 11 = src + BitVec.ofNat 64 n := by
    have eq := out 11 bound (by simp)
    change a.integer.reg 11 = s.integer.reg 8 + s.integer.reg 12 at eq
    rwa [srcReg, count] at eq
  have a12 : a.integer.reg 12 = BitVec.ofNat 64 n := (out 12 (.var 12) (by simp)).trans count
  have a14 : a.integer.reg 14 = dst - src - 1 := by
    have eq := out 14 bias (by simp)
    change a.integer.reg 14 = (-1 : Word) * s.integer.reg 8 + s.integer.reg 14 + (-1) at eq
    rw [eq, dstReg, srcReg]
    have unit : (1 : Word) * src = src := BitVec.one_mul _
    rw [BitVec.neg_mul, unit, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_comm (-src) dst]
  have a15 : a.integer.reg 15 = src := (out 15 (.var 8) (by simp)).trans srcReg
  obtain ⟨b, choose, tail⟩ := take_region_step rest (bodyAt aPc (by decide +kernel) (by decide))
  have branched := branch_step (raw := (.compressed, 0xca11)) (op := .beq) (r := 12) (q := 0)
    (off := 20) image aPc (by decide +kernel) (by decide) (by decide) choose
  have b2 : b.integer.reg 2 = s.integer.reg 2 := by rw [branched, State.setPc_reg, a2]
  have bMem : b.integer.mem = s.integer.mem := by rw [branched, State.setPc_mem, mem]
  by_cases empty : n = 0
  · have bPc : b.integer.pc = 0xc9aa2 := by rw [branched, State.setPc, a12, empty]; rfl
    obtain ⟨done, sp, link, frame⟩ := memcpy_pop image bPc tail
    exact ⟨done, by rw [sp, b2], by rw [link, frame, b2], fun x _ => congrFun (frame.trans bMem) x⟩
  · have np : 0 < n := Nat.pos_of_ne_zero empty
    have nonzero : a.integer.reg 12 ≠ 0 := by
      rw [a12]
      intro zero
      have eq := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite] at eq
      exact empty eq
    have bPc : b.integer.pc = 0xc9a90 := by
      rw [branched]
      simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nonzero,
        Bool.false_eq_true, ite_false]
      rfl
    have localTail (q : NoCompiler.ISA.RV64.Mixed.State) (h : Person.Program.Tensor.EvalFrame.MemcpyTailPC q) :
        MemcpyPC q.integer.pc ∧ q.integer.pc ≠ 0xc9a28 ∧ q.integer.pc ≠ 0xc9aae ∧
          q.integer.pc ≠ 0xc9ab0 := by
      have inside : q.integer.pc ∈ [0xc9a90, 0xc9a94, 0xc9a96, 0xc9a9a, 0xc9a9e] := h
      have checked : ([0xc9a90, 0xc9a94, 0xc9a96, 0xc9a9a, 0xc9a9e] : List Word).all
          (fun p => isMemcpyPC p && p != 0xc9a28 && p != 0xc9aae && p != 0xc9ab0) = true := by
        decide +kernel
      have h := List.all_eq_true.mp checked _ inside
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      exact ⟨isMemcpyPC_sound h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    obtain ⟨c, copy, epilogue⟩ := split_run (D := Person.Program.Tensor.EvalFrame.MemcpyTailPC)
      (fun q h => ⟨(localTail q h).1, (localTail q h).2.2.2⟩) tail
    have start : Person.Program.Tensor.EvalFrame.MemcpyTailAt dst src n 0 b.integer :=
      ⟨bPc, by rw [branched, State.setPc_reg, a15]; simp, by rw [branched, State.setPc_reg, a11],
        by rw [branched, State.setPc_reg, a14], np⟩
    obtain ⟨cPc, trace⟩ := Person.Program.Tensor.EvalFrame.memcpy_tail_run image finite start copy
    have frame := Person.Program.Tensor.EvalFrame.memcpy_hardware_frame image trace
    have c2 := memcpy_sp_in_run image
      (fun q h => ⟨(localTail q h).1, (localTail q h).2.1, (localTail q h).2.2.1⟩) copy
    obtain ⟨done, sp, link, epilogueMem⟩ := memcpy_pop image cPc epilogue
    refine ⟨done, by rw [sp, c2, b2], by rw [link, epilogueMem, c2, b2], ?_⟩
    intro x outside
    rw [epilogueMem, frame x (by omega), bMem]

#print axioms memcpy_tail_finish

private theorem memcpy_link_step {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {pc to back : Word} {raw : BitVec 32} {off : BitVec 21}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = pc)
    (bound : fetchG Person.Program.Original.getL 0x8341c pc = some (.ordinary, raw))
    (zones : ¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc)
    (decode : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, raw) = some (.integer (.jal 1 off)))
    (target : pc + off.signExtend 64 = to) (alignedPc : aligned to 2)
    (link : pc + 4 = back)
    (step : NoCompiler.ISA.RV64.Mixed.Step img P s t) :
    t.integer = (s.integer.setReg 1 back).setPc to := by
  have left : Person.Program.Original.imgL.fetch s.integer.pc = some (.ordinary, raw) := by
    rw [entry, Person.Program.Original.fetchL, bound]
  have fetched : img.fetch s.integer.pc = some (.ordinary, raw) := by
    rcases image with rfl | rfl
    · exact left
    · have agree := Person.ConvHot.hfetch pc zones.1 zones.2
      rw [entry] at left ⊢
      exact agree.symm.trans left
  have result := execInteger_of_bound fetched decode step
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, entry, target, alignedPc, ite_true] at result
  change some ((s.integer.setReg 1 (pc + 4)).setPc to) = some t.integer at result
  rw [link] at result
  exact (Option.some.inj result).symm

private theorem memcpy_word_dispatch {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {words : Nat} {dst src : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a66) (live : s.integer.exit = none)
    (dstReg : s.integer.reg 19 = dst) (srcReg : s.integer.reg 8 = src)
    (count : (s.integer.reg 9).toNat / 8 = words)
    (positive : 0 < words) (within : 8*words < 2 ^ 64)
    (table : ∀ j < 32, s.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
      (Person.Program.Original.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC s t) :
    ∃ u, u.integer.pc = 0xc9a78 ∧ u.integer.exit = none ∧
      u.integer.reg 2 = s.integer.reg 2 ∧ u.integer.reg 8 = src ∧
      u.integer.reg 9 = s.integer.reg 9 ∧ u.integer.reg 19 = dst ∧
      (∀ x, 8*words ≤ (x - dst).toNat → u.integer.mem x = s.integer.mem x) ∧
      Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC u t := by
  have plan : checked img.fetch 0xc9a72 memcpyWordSetup = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨a, aPc, regs, rest⟩ := replay_region plan pc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) run
  let wordCount : Tm := .sh .srli (.var 9) 3
  let sourceBits : Tm := .rop .and (.var 8) (.lit 7)
  obtain ⟨out, _, aMem⟩ := observe_reg_only
    (values := [(2, .var 2), (8, .var 8), (9, .var 9), (10, .var 19),
      (12, wordCount), (15, sourceBits), (19, .var 19)])
    plan pc live (by decide +kernel) (by decide +kernel) regs
  have a2 : a.integer.reg 2 = s.integer.reg 2 := out 2 (.var 2) (by simp)
  have a8 : a.integer.reg 8 = src := (out 8 (.var 8) (by simp)).trans srcReg
  have a9 : a.integer.reg 9 = s.integer.reg 9 := out 9 (.var 9) (by simp)
  have a10 : a.integer.reg 10 = dst := (out 10 (.var 19) (by simp)).trans dstReg
  have a12 : a.integer.reg 12 = BitVec.ofNat 64 words := by
    have shifted := out 12 wordCount (by simp)
    change a.integer.reg 12 = s.integer.reg 9 >>> 3 at shifted
    apply BitVec.eq_of_toNat_eq
    rw [shifted, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : words < 2^64)]
    exact count
  have a15 := out 15 sourceBits (by simp)
  have a19 : a.integer.reg 19 = dst := (out 19 (.var 19) (by simp)).trans dstReg
  obtain ⟨b, choose, branchRun⟩ := take_region_step rest (bodyAt aPc (by decide +kernel) (by decide))
  have chosen := branch_step (raw := (.compressed, 0xe3a1)) (op := .bne) (r := 15) (q := 0)
    (off := 64) image aPc (by decide +kernel) (by decide) (by decide) choose
  by_cases alignedSource : a.integer.reg 15 = 0
  · have bPc : b.integer.pc = 0xc9a74 := by rw [chosen, State.setPc, alignedSource]; rfl
    obtain ⟨c, jump, helper⟩ := take_region_step branchRun (bodyAt bPc (by decide +kernel) (by decide))
    have mapped := memcpy_link_step (raw := 0x775000ef) (off := 3956) (to := 0xca9e8) (back := 0xc9a78)
      image bPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) jump
    have cLive : c.integer.exit = none := by
      rw [mapped, State.setPc_exit, State.setReg_exit]
      cases jump with | exec _ _ alive _ _ => exact alive
    obtain ⟨u, endPc, endLive, same, frame, suffix⟩ := copy_words_and_return image
      (Or.inl ⟨by rw [mapped]; rfl, by
        rw [mapped, State.setPc_mem, State.setReg_mem, chosen, State.setPc_mem, aMem]
        exact table⟩)
      (by rw [mapped, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)])
      (by decide) (by decide) cLive
      (by rw [mapped, State.setPc_reg, State.reg_setReg_other _ 1 _ 12 (by decide),
        chosen, State.setPc_reg, a12]) positive within helper
    have carried (r : Reg) (hr : r ∈ retainedRegs) (ne : r ≠ 1) :
        u.integer.reg r = a.integer.reg r := by
      rw [same r hr, mapped, State.setPc_reg, State.reg_setReg_other _ 1 _ r ne,
        chosen, State.setPc_reg]
    refine ⟨u, endPc, endLive, ?_, ?_, ?_, ?_, ?_, suffix⟩
    · rw [carried 2 (by decide) (by decide), a2]
    · rw [carried 8 (by decide) (by decide), a8]
    · rw [carried 9 (by decide) (by decide), a9]
    · rw [carried 19 (by decide) (by decide), a19]
    · intro x outside
      have cDst : c.integer.reg 10 = dst := by
        rw [mapped, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide), chosen,
          State.setPc_reg, a10]
      rw [frame x (by rwa [cDst]), mapped, State.setPc_mem, State.setReg_mem, chosen, State.setPc_mem, aMem]
  · have bPc : b.integer.pc = 0xc9ab2 := by
      rw [chosen]
      simp only [State.setPc, evalBr, State.reg_zero, bne_iff_ne.mpr alignedSource, ite_true]
      rfl
    obtain ⟨c, jump, helper⟩ := take_region_step branchRun (bodyAt bPc (by decide +kernel) (by decide))
    have mapped := memcpy_link_step (raw := 0x01c010ef) (off := 4124) (to := 0xcaace) (back := 0xc9ab6)
      image bPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) jump
    have cLive : c.integer.exit = none := by
      rw [mapped, State.setPc_exit, State.setReg_exit]
      cases jump with | exec _ _ alive _ _ => exact alive
    obtain ⟨u, endPc, _, same, frame, suffix⟩ := copy_words_and_return image
      (Or.inr (by rw [mapped]; rfl))
      (by rw [mapped, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)])
      (by decide) (by decide) cLive
      (by rw [mapped, State.setPc_reg, State.reg_setReg_other _ 1 _ 12 (by decide),
        chosen, State.setPc_reg, a12]) positive within helper
    obtain ⟨v, back, continued⟩ := take_region_step suffix (bodyAt endPc (by decide +kernel) (by decide))
    have transfer := direct_jump (word := 0xb7c9) (off := -62) (to := 0xc9a78)
      image endPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) back
    have carried (r : Reg) (hr : r ∈ retainedRegs) (ne : r ≠ 1) :
        v.integer.reg r = a.integer.reg r := by
      rw [transfer, State.setPc_reg, same r hr, mapped, State.setPc_reg,
        State.reg_setReg_other _ 1 _ r ne, chosen, State.setPc_reg]
    refine ⟨v, by rw [transfer]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, continued⟩
    · rw [transfer, State.setPc_exit]
      cases back with | exec _ _ alive _ _ => exact alive
    · rw [carried 2 (by decide) (by decide), a2]
    · rw [carried 8 (by decide) (by decide), a8]
    · rw [carried 9 (by decide) (by decide), a9]
    · rw [carried 19 (by decide) (by decide), a19]
    · intro x outside
      have cDst : c.integer.reg 10 = dst := by
        rw [mapped, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide), chosen,
          State.setPc_reg, a10]
      rw [transfer, State.setPc_mem, frame x (by rwa [cDst]), mapped, State.setPc_mem,
        State.setReg_mem, chosen, State.setPc_mem, aMem]

#print axioms memcpy_word_dispatch

private theorem bytes_word_mask (w : Word) :
    w &&& (-8 : Word) = BitVec.ofNat 64 (8 * (w.toNat / 8)) := by
  have shift : w &&& (-8 : Word) = (w >>> 3) <<< 3 := by
    rw [show (-8 : Word) = BitVec.allOnes 64 <<< 3 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_allOnes]
    by_cases h : 3 ≤ i
    · simp [hi, h, show ¬ i < 3 by omega, show i - 3 < 64 by omega]
    · simp [hi, show i < 3 by omega]
  apply BitVec.eq_of_toNat_eq
  rw [shift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  congr 1
  omega

private theorem bytes_tail_mask (w : Word) :
    w &&& 7 = BitVec.ofNat 64 (w.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change w.toNat &&& 7 = (w.toNat % 8) % 2^64
  rw [show (7 : Nat) = 2^3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem memcpy_words_to_tail {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {dst src : Word} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xc9a66) (live : s.integer.exit = none)
    (dstReg : s.integer.reg 19 = dst) (srcReg : s.integer.reg 8 = src)
    (count : (s.integer.reg 9).toNat = n)
    (positive : 8 ≤ n) (finite : n < 2 ^ 64)
    (table : ∀ j < 32, s.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
      (Person.Program.Original.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC s t) :
    t.integer.pc = 0xc9ab0 ∧ t.integer.reg 2 = s.integer.reg 2 + 48 ∧
      t.integer.reg 1 = loadVal .ld t.integer.mem (s.integer.reg 2 + 40) ∧
      ∀ x, n ≤ (x - dst).toNat → t.integer.mem x = s.integer.mem x := by
  obtain ⟨u, uPc, uLive, usp, uSrc, u9, uDst, copied, after⟩ :=
    memcpy_word_dispatch image entry live dstReg srcReg (by rw [count] : (s.integer.reg 9).toNat / 8 = n / 8)
      (by omega) (by omega) table run
  have checkedSetup : checked img.fetch 0xc9a84 memcpyRestSetup = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨v, vPc, setup, rest⟩ := replay_region checkedSetup uPc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) after
  let full : Tm := .rop .and (.var 9) (.lit (-8))
  let tail : Tm := .rop .and (.var 9) (.lit 7)
  obtain ⟨out, vLive, vMem⟩ := observe_reg_only
    (values := [(2, .var 2), (8, .rop .add (.var 8) full), (12, tail), (14, .rop .add (.var 19) full)])
    checkedSetup uPc uLive (by decide +kernel) (by decide +kernel) setup
  have bits : (u.integer.reg 9).toNat = n := by rw [u9, count]
  have v2 : v.integer.reg 2 = s.integer.reg 2 := (out 2 (.var 2) (by simp)).trans usp
  have v8 := out 8 (.rop .add (.var 8) full) (by simp)
  change v.integer.reg 8 = u.integer.reg 8 + (u.integer.reg 9 &&& (-8 : Word)) at v8
  rw [uSrc, bytes_word_mask, bits] at v8
  have v12 := out 12 tail (by simp)
  change v.integer.reg 12 = u.integer.reg 9 &&& 7 at v12
  rw [bytes_tail_mask, bits] at v12
  have v14 := out 14 (.rop .add (.var 19) full) (by simp)
  change v.integer.reg 14 = u.integer.reg 19 + (u.integer.reg 9 &&& (-8 : Word)) at v14
  rw [uDst, bytes_word_mask, bits] at v14
  obtain ⟨done, sp, link, frame⟩ := memcpy_tail_finish image vPc vLive v14 v8 v12 (by omega) rest
  refine ⟨done, by rw [sp, v2], by rw [link, v2], ?_⟩
  intro x outside
  have tailOutside : n % 8 ≤ (x - (dst + BitVec.ofNat 64 (8*(n/8)))).toNat :=
    limitWord (bound := n) (by omega) finite outside
  rw [frame x tailOutside, vMem, copied x (by omega)]

#print axioms memcpy_words_to_tail

private def peelRetained : List Reg := [2, 9, 10, 11, 19]

private def peelPCs : List Word := [0xc9a52, 0xc9a56, 0xc9a58, 0xc9a5a, 0xc9a5e]

private noncomputable def checkPeelRetained (pc : Word) : Bool :=
  match fetchG Person.Program.Original.getL 0x8341c pc with
  | some raw =>
    match NoCompiler.ISA.RV64.Mixed.decodeFetched raw with
    | some (.integer i) => peelRetained.all (fun r => instrDst i != some r)
    | _ => false
  | none => false

private theorem memcpy_peel_keeps {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) Person.Program.Tensor.EvalFrame.MemcpyPeelPC s t) :
    ∀ r ∈ peelRetained, t.integer.reg r = s.integer.reg r := by
  have checked : peelPCs.all checkPeelRetained = true := by decide +kernel
  have included : peelPCs.all isMemcpyPC = true := by decide +kernel
  intro r member
  induction run with
  | done => rfl
  | @step u v _ active first _ ih =>
    have localPc : u.integer.pc ∈ peelPCs := active
    obtain ⟨raw, i, left, right, decode, _, _, _⟩ := Person.Program.Tensor.EvalFrame.memcpyStoreOperands
      (isMemcpyPC_sound (List.all_eq_true.mp included _ localPc))
    have localRead : fetchG Person.Program.Original.getL 0x8341c u.integer.pc = some raw := by
      simpa only [Person.Program.Original.fetchL] using left
    have holds := List.all_eq_true.mp checked _ localPc
    simp only [checkPeelRetained, localRead, decode] at holds
    have keep := bne_iff_ne.mp (List.all_eq_true.mp holds _ member)
    have fetched := image.elim (fun eq => eq.symm ▸ left) (fun eq => eq.symm ▸ right)
    exact ih.trans (execInteger_reg_other (execInteger_of_bound fetched decode first) keep)

private theorem memcpy_lead {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {dst src : Word} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a40) (live : s.integer.exit = none)
    (dstReg : s.integer.reg 10 = dst) (srcReg : s.integer.reg 11 = src)
    (dstKeep : s.integer.reg 18 = dst) (dstCursor : s.integer.reg 14 = dst)
    (srcKeep : s.integer.reg 8 = src) (count : s.integer.reg 12 = BitVec.ofNat 64 n)
    (large : 15 < n) (finite : n < 2^64)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC s t) :
    ∃ u lead, lead < 8 ∧ u.integer.pc = 0xc9a66 ∧ u.integer.exit = none ∧
      u.integer.reg 2 = s.integer.reg 2 ∧
      u.integer.reg 8 = src + BitVec.ofNat 64 lead ∧
      (u.integer.reg 9).toNat = n - lead ∧
      u.integer.reg 19 = dst + BitVec.ofNat 64 lead ∧
      (∀ x, lead ≤ (x - dst).toNat → u.integer.mem x = s.integer.mem x) ∧
      Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC u t := by
  have countCheck : checked img.fetch 0xc9a4a memcpyLeadCount = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨a, aPc, calcLead, rest⟩ := replay_region countCheck pc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) run
  let pad : Tm := .rop .and (.lit 7) (.rop .mul (.lit (-1)) (.var 10))
  let left : Tm := .rop .add (.var 12) (.rop .mul (.lit (-1)) pad)
  obtain ⟨out, aLive, aMem⟩ := observe_reg_only
    (values := [(2, .var 2), (8, .var 8), (9, left), (10, pad), (11, .var 11),
      (14, .var 14), (18, .var 18)])
    countCheck pc live (by decide +kernel) (by decide +kernel) calcLead
  let lead := ((7 : Word) &&& ((-1 : Word) * dst)).toNat
  have reasonable : lead < 8 := by
    unfold lead
    rw [BitVec.toNat_and]
    have h := (Nat.and_le_left : (7 : Word).toNat &&& (((-1 : Word) * dst).toNat) ≤ (7 : Word).toNat)
    exact Nat.lt_of_le_of_lt h (by decide)
  have padWord : ((7 : Word) &&& ((-1 : Word) * dst)) = BitVec.ofNat 64 lead := by
    unfold lead
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have a0 := out 10 pad (by simp)
  change a.integer.reg 10 = (7 : Word) &&& ((-1 : Word) * s.integer.reg 10) at a0
  rw [dstReg, padWord] at a0
  have a9 := out 9 left (by simp)
  change a.integer.reg 9 = s.integer.reg 12 +
    (-1 : Word) * ((7 : Word) &&& ((-1 : Word) * s.integer.reg 10)) at a9
  have unit : (1 : Word) * BitVec.ofNat 64 lead = BitVec.ofNat 64 lead := BitVec.one_mul _
  rw [dstReg, padWord, count, BitVec.neg_mul, unit, ← BitVec.sub_eq_add_neg] at a9
  have val : a.integer.reg 9 = BitVec.ofNat 64 (n-lead) :=
    a9.trans (BitVec.ofNat_sub_ofNat_of_le (w := 64) n lead (by omega) (by omega))
  have aLeft : (a.integer.reg 9).toNat = n - lead := by
    rw [val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have a2 : a.integer.reg 2 = s.integer.reg 2 := out 2 (.var 2) (by simp)
  have a8 : a.integer.reg 8 = src := (out 8 (.var 8) (by simp)).trans srcKeep
  have a11 : a.integer.reg 11 = src := (out 11 (.var 11) (by simp)).trans srcReg
  have a14 : a.integer.reg 14 = dst := (out 14 (.var 14) (by simp)).trans dstCursor
  have a18 : a.integer.reg 18 = dst := (out 18 (.var 18) (by simp)).trans dstKeep
  obtain ⟨b, choose, suffix⟩ := take_region_step rest (bodyAt aPc (by decide +kernel) (by decide))
  have taken := branch_step (raw := (.compressed, 0xc53d)) (op := .beq) (r := 10) (q := 0)
    (off := 110) image aPc (by decide +kernel) (by decide) (by decide) choose
  by_cases zeroLead : lead = 0
  · have bPc : b.integer.pc = 0xc9ab8 := by rw [taken, State.setPc, a0, zeroLead]; rfl
    have bLive : b.integer.exit = none := by rw [taken, State.setPc_exit]; exact aLive
    have check : checked img.fetch 0xc9aba memcpyNoLead = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨c, cPc, move, path⟩ := replay_region check bPc (by decide +kernel)
      (bodyCoversRows (by decide +kernel)) suffix
    obtain ⟨cOut, cLive, cMem⟩ := observe_reg_only
      (values := [(2, .var 2), (8, .var 8), (9, .var 9), (19, .var 18)]) check bPc bLive
      (by decide +kernel) (by decide +kernel) move
    obtain ⟨u, jump, next⟩ := take_region_step path (bodyAt cPc (by decide +kernel) (by decide))
    have landed := direct_jump (word := 0xb775) (off := -84) (to := 0xc9a66)
      image cPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    refine ⟨u, lead, reasonable, by rw [landed]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, next⟩
    · rw [landed, State.setPc_exit]; exact cLive
    · have saved : c.integer.reg 2 = b.integer.reg 2 := cOut 2 (.var 2) (by simp)
      rw [landed, State.setPc_reg, saved, taken, State.setPc_reg, a2]
    · have saved : c.integer.reg 8 = b.integer.reg 8 := cOut 8 (.var 8) (by simp)
      rw [landed, State.setPc_reg, saved, taken, State.setPc_reg, a8, zeroLead]
      exact (BitVec.add_zero _).symm
    · have saved : c.integer.reg 9 = b.integer.reg 9 := cOut 9 (.var 9) (by simp)
      rw [landed, State.setPc_reg, saved, taken, State.setPc_reg, aLeft]
    · have saved : c.integer.reg 19 = b.integer.reg 18 := cOut 19 (.var 18) (by simp)
      rw [landed, State.setPc_reg, saved, taken, State.setPc_reg, a18, zeroLead]
      exact (BitVec.add_zero _).symm
    · intro x _
      rw [landed, State.setPc_mem, cMem, taken, State.setPc_mem, aMem]
  · have nz : a.integer.reg 10 ≠ 0 := by
      rw [a0]
      intro z
      have eq := congrArg BitVec.toNat z
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
      exact zeroLead eq
    have bPc : b.integer.pc = 0xc9a4c := by
      rw [taken]
      simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nz,
        Bool.false_eq_true, ite_false]
      rfl
    have bLive : b.integer.exit = none := by rw [taken, State.setPc_exit]; exact aLive
    have check : checked img.fetch 0xc9a52 memcpyLeadInit = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨c, cPc, setup, tail⟩ := replay_region check bPc (by decide +kernel)
      (bodyCoversRows (by decide +kernel)) suffix
    let limit : Tm := .rop .add (.var 10) (.var 18)
    obtain ⟨cOut, _, cMem⟩ := observe_reg_only
      (values := [(2, .var 2), (9, .var 9), (10, .var 10), (11, .var 11), (14, .var 14), (19, limit)])
      check bPc bLive (by decide +kernel) (by decide +kernel) setup
    have c14 := cOut 14 (.var 14) (by simp)
    change c.integer.reg 14 = b.integer.reg 14 at c14
    rw [taken, State.setPc_reg, a14] at c14
    have c19 := cOut 19 limit (by simp)
    change c.integer.reg 19 = b.integer.reg 10 + b.integer.reg 18 at c19
    rw [taken, State.setPc_reg, State.setPc_reg, a0, a18, BitVec.add_comm] at c19
    have start : Person.Program.Tensor.EvalFrame.MemcpyPeelAt dst lead 0 c.integer :=
      ⟨cPc, by simpa using c14, c19, Nat.pos_of_ne_zero zeroLead⟩
    have coverPeel (k : NoCompiler.ISA.RV64.Mixed.State) (h : Person.Program.Tensor.EvalFrame.MemcpyPeelPC k) : MemcpyBodyPC k :=
      bodyCoversRows (rows := [
        ⟨0xc9a52, (.ordinary, 0)⟩, ⟨0xc9a56, (.compressed, 0)⟩, ⟨0xc9a58, (.compressed, 0)⟩,
        ⟨0xc9a5a, (.ordinary, 0)⟩, ⟨0xc9a5e, (.ordinary, 0)⟩])
        (by decide +kernel) k h
    obtain ⟨d, copy, after⟩ := split_run coverPeel tail
    obtain ⟨dPc, writes⟩ := Person.Program.Tensor.EvalFrame.memcpy_peel_run image (by omega) start copy
    have frame := Person.Program.Tensor.EvalFrame.memcpy_hardware_frame image writes
    have keeps := memcpy_peel_keeps image copy
    have dLive : d.integer.exit = none := by
      obtain ⟨_, step, _⟩ := take_region_step after (bodyAt dPc (by decide +kernel) (by decide))
      cases step with | exec _ _ alive _ _ => exact alive
    have checkEnd : checked img.fetch 0xc9a66 memcpyLeadDone = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨u, done, finish, next⟩ := replay_region checkEnd dPc (by decide +kernel)
      (bodyCoversRows (by decide +kernel)) after
    let source : Tm := .rop .add (.var 10) (.var 11)
    obtain ⟨uOut, uLive, uMem⟩ := observe_reg_only
      (values := [(2, .var 2), (8, source), (9, .var 9), (19, .var 19)])
      checkEnd dPc dLive (by decide +kernel) (by decide +kernel) finish
    have u2 := uOut 2 (.var 2) (by simp)
    have u8 := uOut 8 source (by simp)
    have u9 := uOut 9 (.var 9) (by simp)
    have u19 := uOut 19 (.var 19) (by simp)
    change u.integer.reg 2 = d.integer.reg 2 at u2
    change u.integer.reg 8 = d.integer.reg 10 + d.integer.reg 11 at u8
    change u.integer.reg 9 = d.integer.reg 9 at u9
    change u.integer.reg 19 = d.integer.reg 19 at u19
    have c2 : c.integer.reg 2 = b.integer.reg 2 := cOut 2 (.var 2) (by simp)
    have c9 : c.integer.reg 9 = b.integer.reg 9 := cOut 9 (.var 9) (by simp)
    have c0 : c.integer.reg 10 = b.integer.reg 10 := cOut 10 (.var 10) (by simp)
    have c11 : c.integer.reg 11 = b.integer.reg 11 := cOut 11 (.var 11) (by simp)
    refine ⟨u, lead, reasonable, done, uLive, ?_, ?_, ?_, ?_, ?_, next⟩
    · rw [u2, keeps 2 (by decide), c2, taken, State.setPc_reg, a2]
    · rw [u8, keeps 10 (by decide), keeps 11 (by decide), c0, c11, taken,
        State.setPc_reg, State.setPc_reg, a0, a11, BitVec.add_comm]
    · rw [u9, keeps 9 (by decide), c9, taken, State.setPc_reg, aLeft]
    · rw [u19, keeps 19 (by decide), c19]
    · intro x outside
      rw [uMem, frame x (by omega), cMem, taken, State.setPc_mem, aMem]

#print axioms memcpy_lead

/-- The linked libc copy preserves the bytes outside its exact requested
destination and 48-byte scratch frame. The protected table hypothesis
binds the aligned helper's runtime dispatch to immutable ELF bytes. -/
theorem libc_memcpy_contract {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a28) (live : s.integer.exit = none)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.integer.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (s.integer.reg 2 - 48)).toNat ∧
      (s.integer.reg 12).toNat ≤ (x - s.integer.reg 10).toNat)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC s t) :
    t.integer.pc = 0xc9ab0 ∧ t.integer.reg 2 = s.integer.reg 2 ∧
      (∀ x, ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint s.integer x → t.integer.mem x = s.integer.mem x) ∧
      ((∀ i < 8, (s.integer.reg 12).toNat ≤
          (s.integer.reg 2 - 8 + BitVec.ofNat 64 i - s.integer.reg 10).toNat) →
        t.integer.reg 1 = s.integer.reg 1) := by
  let n := (s.integer.reg 12).toNat
  have finite : n < 2^64 := (s.integer.reg 12).isLt
  have view : s.integer.reg 12 = BitVec.ofNat 64 n := by
    unfold n
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have check : checked img.fetch 0xc9a3c memcpyPush = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨a, aPc, push, rest⟩ := replay_region check pc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) run
  obtain ⟨a2, a8, a10, a11, a12, a14, a15, a18, aLive, aLink, aMem⟩ := memcpy_push image pc live push
  obtain ⟨b, choose, tail⟩ := take_region_step rest (bodyAt aPc (by decide +kernel) (by decide))
  have branch := branch_step (raw := (.ordinary, 0x04c7f463)) (op := .bgeu) (r := 15) (q := 12)
    (off := 72) image aPc (by decide +kernel) (by decide) (by decide) choose
  have bLive : b.integer.exit = none := by rw [branch, State.setPc_exit]; exact aLive
  have b2 : b.integer.reg 2 = s.integer.reg 2 - 48 := by rw [branch, State.setPc_reg, a2]
  have b8 : b.integer.reg 8 = s.integer.reg 11 := by rw [branch, State.setPc_reg, a8]
  have b10 : b.integer.reg 10 = s.integer.reg 10 := by rw [branch, State.setPc_reg, a10]
  have b11 : b.integer.reg 11 = s.integer.reg 11 := by rw [branch, State.setPc_reg, a11]
  have b12 : b.integer.reg 12 = BitVec.ofNat 64 n := by rw [branch, State.setPc_reg, a12, view]
  have b14 : b.integer.reg 14 = s.integer.reg 10 := by rw [branch, State.setPc_reg, a14]
  have b18 : b.integer.reg 18 = s.integer.reg 10 := by rw [branch, State.setPc_reg, a18]
  have bMem : ∀ x, 48 ≤ (x - (s.integer.reg 2 - 48)).toNat →
      b.integer.mem x = s.integer.mem x := by
    intro x h
    rw [branch, State.setPc_mem, aMem x h]
  have outsideFrame (x : Word) (outside : ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint s.integer x) :
      48 ≤ (x - (s.integer.reg 2 - 48)).toNat ∧ n ≤ (x - s.integer.reg 10).toNat :=
    ⟨Nat.le_of_not_gt (outside ∘ Or.inl), Nat.le_of_not_gt (outside ∘ Or.inr)⟩
  have saved : loadVal .ld b.integer.mem (s.integer.reg 2 - 8) = s.integer.reg 1 := by
    rw [branch, State.setPc_mem]
    exact aLink
  have saveAddress : b.integer.reg 2 + 40 = s.integer.reg 2 - 8 := by
    rw [b2, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show -(48 : Word) + 40 = -(8 : Word) by decide]
    exact (BitVec.sub_eq_add_neg _ _).symm
  have restoreLink (read : t.integer.reg 1 = loadVal .ld t.integer.mem (s.integer.reg 2 - 8))
      (preserved : ∀ x, n ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = b.integer.mem x)
      (separate : ∀ i < 8, n ≤ (s.integer.reg 2 - 8 + BitVec.ofNat 64 i - s.integer.reg 10).toNat) :
      t.integer.reg 1 = s.integer.reg 1 := by
    rw [read, ← saved]
    exact loadVal_congr .ld (readLE_congr fun i hi => preserved _ (separate i hi))
  have needs : (15 : Word).ult (s.integer.reg 12) = decide (15 < n) := rfl
  by_cases small : n ≤ 15
  · have bPc : b.integer.pc = 0xc9a84 := by
      rw [branch, State.setPc, a15, a12]
      simp only [evalBr, needs, decide_eq_false (Nat.not_lt_of_ge small), Bool.not_false, ite_true]
      rfl
    obtain ⟨done, sp, link, frame⟩ := memcpy_tail_finish image bPc bLive b14 b8 b12 finite tail
    refine ⟨done, by rw [sp, b2, BitVec.sub_add_cancel], ?_, restoreLink (by rwa [saveAddress] at link) frame⟩
    intro x outside
    obtain ⟨stack, dest⟩ := outsideFrame x outside
    rw [frame x dest, bMem x stack]
  · have large : 15 < n := by omega
    have bPc : b.integer.pc = 0xc9a40 := by
      rw [branch, State.setPc, a15, a12]
      simp only [evalBr, needs, decide_eq_true large, Bool.not_true, Bool.false_eq_true, ite_false]
      rfl
    obtain ⟨u, lead, leadLt, uPc, uLive, u2, u8, u9, u19, front, after⟩ :=
      memcpy_lead image bPc bLive b10 b11 b18 b14 b8 b12 large finite tail
    have tableAtCall : ∀ j < 32, u.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
        (Person.Program.Original.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0 := by
      intro j bound
      obtain ⟨initial, offStack, offDst⟩ := table j bound
      rw [front _ (by omega), bMem _ offStack, initial]
    obtain ⟨done, sp, link, back⟩ := memcpy_words_to_tail image uPc uLive u19 u8 u9
      (by omega) (by omega) tableAtCall after
    have preserve (x : Word) (dest : n ≤ (x - s.integer.reg 10).toNat) :
        t.integer.mem x = b.integer.mem x := by
      have tailOutside : n-lead ≤ (x - (s.integer.reg 10 + BitVec.ofNat 64 lead)).toNat :=
        limitWord (bound := n) (by omega) finite dest
      rw [back x tailOutside, front x (by omega)]
    rw [u2, saveAddress] at link
    refine ⟨done, by rw [sp, u2, b2, BitVec.sub_add_cancel], ?_, restoreLink link preserve⟩
    intro x outside
    obtain ⟨stack, dest⟩ := outsideFrame x outside
    rw [preserve x dest, bMem x stack]

theorem libc_memcpy_frame {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a28) (live : s.integer.exit = none)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.integer.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (s.integer.reg 2 - 48)).toNat ∧
      (s.integer.reg 12).toNat ≤ (x - s.integer.reg 10).toNat)
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step img P) MemcpyBodyPC s t) :
    t.integer.pc = 0xc9ab0 ∧ t.integer.reg 2 = s.integer.reg 2 ∧
      ∀ x, ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint s.integer x → t.integer.mem x = s.integer.mem x := by
  obtain ⟨done, sp, frame, _⟩ := libc_memcpy_contract image pc live table run
  exact ⟨done, sp, frame⟩

theorem libc_memcpy_process_frame {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0xc9a28) (live : s.cpu.integer.exit = none)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.cpu.integer.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (s.cpu.integer.reg 2 - 48)).toNat ∧
      (s.cpu.integer.reg 12).toNat ≤ (x - s.cpu.integer.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => MemcpyBodyPC c.cpu) s t) :
    t.cpu.integer.pc = 0xc9ab0 ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      ∀ x, ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint s.cpu.integer x →
        t.cpu.integer.mem x = s.cpu.integer.mem x :=
  libc_memcpy_frame image pc live table (memcpy_process_run image supportsBody run)


#print axioms libc_memcpy_process_frame

end Person.Program.Runtime.Memcpy
