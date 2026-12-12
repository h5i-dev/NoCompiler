import Person.Program.Startup.Evidence
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Local caller facts for the exact original and final images. The link from
the dispatcher and the saved return slot are distinct proof obligations. -/
namespace Person.Program.Caller.Evidence
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64
open Person.Program.Caller.ReturnEvidence (Kdead original_ret_word reach_after_unmodeled_syscall)
open Person.Generated.HotPatch.ScansRequant (K)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def words : List (Word × BitVec 32) := [
  (0x8be18, 0x00000b13), (0x8be1c, 0x000b0513),
  (0x8be20, 0x13813083), (0x8be24, 0x13013403),
  (0x8be28, 0x12813483), (0x8be2c, 0x12013903),
  (0x8be30, 0x11813983), (0x8be34, 0x11013a03),
  (0x8be38, 0x10813a83), (0x8be3c, 0x10013b03),
  (0x8be40, 0x0f813b83), (0x8be44, 0x14010113),
  (0x8be48, 0x00008067),
  (0x89f34, 0x018d3603), (0x89f40, 0x000600e7),
  (0x89f44, 0x01843583), (0x89f48, 0x0005b603),
  (0x89f4c, 0x02863603), (0x89f50, 0x00050a13),
  (0x89f54, 0x00058513), (0x89f58, 0x000600e7),
  (0x8b8d0, 0x0008c6b7), (0x8b8d4, 0x8f468693),
  (0x8b8f4, 0xec010113), (0x8b8f8, 0x12113c23),
  (0x8f464, 0xffffe097), (0x8f468, 0x790080e7),
  (0x8f46c, 0x0d813583), (0x8f470, 0x00b5053b)]

private def fetchSlice (p : Word) : Option (NoCompiler.ISA.RV64.Mixed.Width × BitVec 32) :=
  (words.lookup p).map (fun w => (.ordinary, w))

private theorem slice_lookup_mem {xs : List (Word × BitVec 32)} {p raw}
    (lookup : xs.lookup p = some raw) : (p, raw) ∈ xs := by
  induction xs with
  | nil => simp at lookup
  | cons entry rest ih =>
    obtain ⟨addr, instr⟩ := entry
    by_cases same : p = addr
    · subst addr
      simp at lookup
      subst instr
      exact List.mem_cons_self
    · have notSame : (p == addr) = false := by simp [same]
      simp only [List.lookup, notSame] at lookup
      exact List.mem_cons_of_mem _ (ih lookup)

private theorem original_words : words.all (fun entry => decide
    (NoCompiler.Deployment.RV64.Elf.fetchG Person.Program.Original.getL 0x8341c entry.1 =
      some (.ordinary, entry.2))) = true := by decide +kernel

private theorem original_fetch {p w} (h : fetchSlice p = some w) :
    Person.Program.Original.imgL.fetch p = some w := by
  obtain ⟨raw, lookup, eq⟩ := Option.map_eq_some_iff.mp h
  subst w
  rw [Person.Program.Original.fetchL]
  exact of_decide_eq_true (List.all_eq_true.mp original_words (p, raw) (slice_lookup_mem lookup))

private theorem outside_patches : words.all (fun entry => decide
    (¬ Person.ConvHot.Dc.mem entry.1 ∧ ¬ Person.ConvHot.Dq.mem entry.1)) = true := by
  decide +kernel

private theorem final_fetch {p w} (h : fetchSlice p = some w) :
    Person.ConvHot.imgR.fetch p = some w := by
  obtain ⟨raw, lookup, _⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hc, hq⟩ :=
    of_decide_eq_true (List.all_eq_true.mp outside_patches (p, raw) (slice_lookup_mem lookup))
  rw [← Person.ConvHot.hfetch p hc hq]
  exact original_fetch h

private def inherited : List Reg := [5, 6, 7, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

def epilogue : List Word :=
  [0x8be18, 0x8be1c, 0x8be20, 0x8be24, 0x8be28, 0x8be2c, 0x8be30,
    0x8be34, 0x8be38, 0x8be3c, 0x8be40, 0x8be44]

private theorem deadStepOnSlice {img : NoCompiler.ISA.RV64.Mixed.Image} {pc : Word} {M : DeadMap} {raw}
    (fetch : img.fetch pc = some raw) (slice : fetchSlice pc = some raw)
    (check : deadStepOk fetchSlice M pc = true) :
    deadStepOk img.fetch M pc = true := by
  simpa only [deadStepOk, fetch, slice] using check

theorem final_epilogue_dead_steps (pc : Word) (atEpilogue : pc ∈ epilogue) :
    deadStepOk Person.ConvHot.imgR.fetch Kdead pc = true := by
  have checked : epilogue.all (fun p => (fetchSlice p).isSome &&
      deadStepOk fetchSlice Kdead p) = true := by decide +kernel
  have both := List.all_eq_true.mp checked pc atEpilogue
  simp only [Bool.and_eq_true] at both
  obtain ⟨present, valid⟩ := both
  obtain ⟨raw, fetch⟩ := Option.isSome_iff_exists.mp present
  exact deadStepOnSlice (final_fetch fetch) fetch valid

private def retPost (dead : List Reg) : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool :=
  postV (fun _ => some (.ordinary, 0x00008067)) [(0x8be48, dead)] 0x8be48

private theorem retPost_eq {F : Word → Option (NoCompiler.ISA.RV64.Mixed.Width × BitVec 32)}
    {M : DeadMap} {dead : List Reg} (fetch : F 0x8be48 = some (.ordinary, 0x00008067))
    (lookup : M.lookup 0x8be48 = some dead) :
    postV F M 0x8be48 = retPost dead := by
  unfold retPost postV postAt vAt
  rw [fetch, lookup]
  rfl

private def relaxedInherited : List Reg := [5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

private theorem relaxedLookup : Kdead.lookup 0x8be48 = some relaxedInherited := by decide +kernel

/-- Both existing maps mark every integer register live at the dispatcher
continuation. Losing an inherited register therefore fails the jump check,
even if a1 agrees and the return target is the dispatcher. -/
theorem existing_dispatcher_coverage :
    vLe (vAt K 0x89f44) (postV Person.Program.Original.imgL.fetch K 0x8be48) = false ∧
    vLe (vAt Kdead 0x89f44) (postV Person.Program.Original.imgL.fetch Kdead 0x8be48) = false := by
  have strictMissing : K.lookup 0x89f44 = none := by decide +kernel
  have relaxedMissing : Kdead.lookup 0x89f44 = none := by decide +kernel
  have strictSource : K.lookup 0x8be48 = some inherited := by decide +kernel
  have strictCheck : vLe (fun _ => true) (retPost inherited) = false := by decide +kernel
  have relaxedCheck : vLe (fun _ => true) (retPost relaxedInherited) = false := by decide +kernel
  constructor
  · calc
      _ = vLe (fun _ => true) (retPost inherited) := by
        rw [vAt_none strictMissing, retPost_eq original_ret_word strictSource]
      _ = false := strictCheck
  · calc
      _ = vLe (fun _ => true) (retPost relaxedInherited) := by
        rw [vAt_none relaxedMissing, retPost_eq original_ret_word relaxedLookup]
      _ = false := relaxedCheck

/-- The existing strict whole-program jump hypothesis rules out the real
dispatcher edge whenever the source is reached. -/
theorem strict_contract_excludes_dispatcher {E : NoCompiler.ISA.RV64.Rel.Replacement.Context.SysEnv}
    {initial s t : NoCompiler.ISA.RV64.Mixed.State}
    (coverage : DeadJumpHyp E Person.Program.Original.imgL fullDom initial K Person.Generated.HotPatch.ScansRequant.Xd)
    (reached : ReachedM E Person.Program.Original.imgL fullDom initial s)
    (sourcePc : s.integer.pc = 0x8be48#64) (targetPc : t.integer.pc = 0x89f44#64)
    (live : s.integer.exit = none)
    (step : NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top s t) : False := by
  have marked : Person.Generated.HotPatch.ScansRequant.Xd.contains s.integer.pc = true := by
    rw [sourcePc]
    decide +kernel
  have check := coverage s t reached ⟨fullDom_mem _, live⟩ marked step
  rw [sourcePc, targetPc] at check
  exact Bool.noConfusion (existing_dispatcher_coverage.1.symm.trans check)

/-- Candidate local coverage, from the dispatcher load up to its own
indirect call. A callee-entry coverage proof is needed at 0x89f58. -/
def dispatcherMap : DeadMap := [
  (0x89f44, 11 :: inherited),
  (0x89f48, inherited),
  (0x89f4c, inherited.erase 12),
  (0x89f50, inherited.erase 12),
  (0x89f54, inherited.erase 12),
  (0x89f58, inherited.erase 12)]

theorem dispatcher_return_coverage :
    vLe (vAt dispatcherMap 0x89f44)
      (postV Person.Program.Original.imgL.fetch Kdead 0x8be48) = true := by
  have checked : vLe (vAt dispatcherMap 0x89f44) (retPost relaxedInherited) = true := by
    decide +kernel
  exact (congrArg (vLe (vAt dispatcherMap 0x89f44)) (retPost_eq original_ret_word relaxedLookup)).trans checked

def dispatcherPrefix : List Word := [0x89f44, 0x89f48, 0x89f4c, 0x89f50, 0x89f54]

theorem final_dispatcher_dead_steps (pc : Word) (inPrefix : pc ∈ dispatcherPrefix) :
    deadStepOk Person.ConvHot.imgR.fetch dispatcherMap pc = true := by
  have checked : dispatcherPrefix.all (fun p => (fetchSlice p).isSome &&
      deadStepOk fetchSlice dispatcherMap p) = true := by decide +kernel
  have both := List.all_eq_true.mp checked pc inPrefix
  simp only [Bool.and_eq_true] at both
  obtain ⟨present, valid⟩ := both
  obtain ⟨raw, fetch⟩ := Option.isSome_iff_exists.mp present
  exact deadStepOnSlice (final_fetch fetch) fetch valid

/-- Both straight-line portions run under the checked local register map.
The intermediate return and the next dispatcher call have their own target
obligations. -/
theorem paired_caller_prefix_step {Kc : DeadMap} {Z : Word → Prop}
    {l l' r : NoCompiler.ISA.RV64.Mixed.State}
    (site : (Kc = Kdead ∧ l.integer.pc ∈ epilogue) ∨
      (Kc = dispatcherMap ∧ l.integer.pc ∈ dispatcherPrefix))
    (step : NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top l l')
    (reads : ∀ raw op, Person.Program.Original.imgL.fetch l.integer.pc = some raw →
      NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op →
      ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) l, NoCompiler.Rel.Replacement.MissesRd Z e)
    (agree : AgV (vAt Kc l.integer.pc) Z l r) :
    ∃ r', NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top r r' ∧
      AgV (vAt Kc l'.integer.pc) Z l' r' := by
  have both : (epilogue ++ dispatcherPrefix).all (fun p => (fetchSlice p).isSome) = true := by
    decide +kernel
  have inside : l.integer.pc ∈ epilogue ++ dispatcherPrefix := by
    rcases site with h | h
    · exact List.mem_append.mpr (.inl h.2)
    · exact List.mem_append.mpr (.inr h.2)
  obtain ⟨raw, word⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp both _ inside)
  have exactFetch := (original_fetch word).trans (final_fetch word).symm
  have check : deadStepOk Person.ConvHot.imgR.fetch Kc l.integer.pc = true := by
    rcases site with ⟨rfl, beforeRet⟩ | ⟨rfl, afterRet⟩
    · exact final_epilogue_dead_steps _ beforeRet
    · exact final_dispatcher_dead_steps _ afterRet
  have leftCheck : deadStepOk Person.Program.Original.imgL.fetch Kc l.integer.pc = true := by
    simpa only [deadStepOk, original_fetch word, final_fetch word] using check
  exact step_congrV step leftCheck exactFetch reads agree

theorem final_depthwise_link_words :
    Person.ConvHot.imgR.fetch 0x8f464 = some (.ordinary, 0xffffe097) ∧
    Person.ConvHot.imgR.fetch 0x8f468 = some (.ordinary, 0x790080e7) ∧
    Person.ConvHot.imgR.fetch 0x8f46c = some (.ordinary, 0x0d813583) ∧
    decode 0x0d813583#32 = some (.load .ld 11 2 216) :=
  ⟨final_fetch (by rfl), final_fetch (by rfl), final_fetch (by rfl), rfl⟩

theorem final_dispatcher_call {s : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = 0x89f40#64) (callback : s.integer.reg 12 = 0x8b8f4#64)
    (live : s.integer.exit = none) :
    ∃ t, NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top s t ∧
      t.integer.pc = 0x8b8f4#64 ∧ t.integer.reg Reg.ra = 0x89f44#64 := by
  let t := {s with integer := (s.integer.setReg Reg.ra 0x89f44).setPc 0x8b8f4}
  have fetch : Person.ConvHot.imgR.fetch s.integer.pc = some (.ordinary, 0x000600e7) := by
    rw [pc]
    exact final_fetch (by rfl)
  have effect : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer (.jalr 1 12 0)) s = some t := by
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, pc, callback]
    rfl
  exact ⟨t, .exec (op := .integer (.jalr 1 12 0)) fetch rfl live
    (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top (.jalr 1 12 0) s.integer (by decide)) effect, rfl, by
    simp [t, NoCompiler.ISA.RV64.State.reg, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.upd, Reg.ra]⟩

private theorem final_int_step {s t : NoCompiler.ISA.RV64.Mixed.State} {raw : BitVec 32} {i : Instr}
    (fetch : fetchSlice s.integer.pc = some (.ordinary, raw))
    (decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, raw) = some (.integer i))
    (live : s.integer.exit = none) (ordinary : i ≠ .ecall)
    (effect : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer i) s = some t) :
    NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top s t :=
  .exec (final_fetch fetch) decoded live (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top i s.integer ordinary) effect

/-- The actual Depthwise call instruction sets its link to the preceding
load, rather than to the arithmetic instruction at 0x8f470. -/
theorem final_depthwise_call {s : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = 0x8f464#64) (live : s.integer.exit = none) :
    ∃ u t, NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top s u ∧
      NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top u t ∧
      t.integer.pc = 0x8dbf4#64 ∧ t.integer.reg Reg.ra = 0x8f46c#64 := by
  let u := {s with integer := (s.integer.setReg Reg.ra 0x8d464).setPc 0x8f468}
  let t := {u with integer := (u.integer.setReg Reg.ra 0x8f46c).setPc 0x8dbf4}
  have fetch : fetchSlice s.integer.pc = some (.ordinary, 0xffffe097) := by rw [pc]; rfl
  have first : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer (.auipc 1 0xffffe)) s = some u := by
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, pc]
    rfl
  have liveU : u.integer.exit = none := by simpa [u] using live
  have ra : u.integer.reg 1 = 0x8d464#64 := by
    simp [u, Reg.ra, NoCompiler.ISA.RV64.State.reg_setReg_same]
  have second : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer (.jalr 1 1 1936)) u = some t := by
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, ra]
    rfl
  exact ⟨u, t, final_int_step fetch rfl live (by decide) first,
    final_int_step (by rfl) rfl liveU (by decide) second, rfl, by
      simp [t, Reg.ra, NoCompiler.ISA.RV64.State.reg_setReg_same]⟩

/-- Starting with the callback link, ConvEval allocates its 320-byte frame
and stores the link at offset 312. The saved slot is eight bytes below the
incoming stack pointer. -/
theorem final_conv_saves_link {s : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = 0x8b8f4#64) (link : s.integer.reg Reg.ra = 0x89f44#64)
    (live : s.integer.exit = none) (alignedSp : aligned (s.integer.reg Reg.sp) 8) :
    ∃ u v, NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top s u ∧
      NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top u v ∧
      v.integer.pc = 0x8b8fc#64 ∧ v.integer.exit = none ∧
      v.integer.reg Reg.sp = s.integer.reg Reg.sp - 320 ∧
      read64 v.integer.mem (v.integer.reg Reg.sp + 312) = 0x89f44#64 := by
  let sp := s.integer.reg Reg.sp - 320
  let u := { s with integer := (s.integer.setReg Reg.sp sp).setPc 0x8b8f8 }
  let v := { u with integer := (u.integer.setMem
    (writeLE u.integer.mem (sp + 312) (0x89f44#64).toNat 8)).setPc 0x8b8fc }
  have uSp : u.integer.reg Reg.sp = sp := by
    simp [u, Reg.sp, NoCompiler.ISA.RV64.State.reg_setReg_same]
  have uLink : u.integer.reg Reg.ra = 0x89f44#64 := by
    simpa [u, show Reg.ra ≠ Reg.sp by decide] using link
  have ulive : u.integer.exit = none := by simpa [u] using live
  have addr : ea u.integer 2 312 = sp + 312 := by
    change u.integer.reg Reg.sp + 312 = _
    rw [uSp]
  have align : aligned (ea u.integer 2 312) 8 := by
    rw [addr, show sp + 312 = s.integer.reg Reg.sp + 0xfffffffffffffff8#64 by
      dsimp [sp]
      bv_omega]
    exact aligned_add_ofNat (m := 0xfffffffffffffff8) alignedSp (by decide) (by decide)
  have start : fetchSlice s.integer.pc = some (.ordinary, 0xec010113) := by
    rw [pc]
    rfl
  have alloc : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer (.iop .addi 2 2 0xec0)) s = some u := by
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, evalI, pc]
    change some { s with integer := ((s.integer.setReg Reg.sp
      (s.integer.reg Reg.sp + 0xfffffffffffffec0#64)).setPc 0x8b8f8).setPc 0x8b8f8 } = some u
    rw [show s.integer.reg Reg.sp + 0xfffffffffffffec0#64 = sp by dsimp [sp]; bv_omega]
    rfl
  have save : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer (.store .sd 2 1 312)) u = some v := by
    have value : u.integer.reg 1 = 0x89f44#64 := uLink
    have alignedSlot : aligned (sp + 312) 8 := addr ▸ align
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, StOp.width,
      addr, value, alignedSlot, ite_true, Option.map_some]
    rfl
  refine ⟨u, v, final_int_step start rfl live (by decide) alloc,
    final_int_step (by rfl) rfl ulive (by decide) save, rfl, ?_, ?_, ?_⟩
  · simpa [v] using ulive
  · simpa [v, sp] using uSp
  · simp only [v, NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.setMem_reg, NoCompiler.ISA.RV64.State.setPc_mem, NoCompiler.ISA.RV64.State.setMem_mem, uSp]
    exact read64_writeLE_same _ _ _

/-- For a reached graph dispatcher call whose registered callback is ConvEval,
the exact final ELF reaches the saved-link state with the dispatcher return
address. The callback value is the remaining registration invariant. -/
theorem reached_dispatcher_saves_link {E : NoCompiler.ISA.RV64.Rel.Replacement.Context.SysEnv} {initial s : NoCompiler.ISA.RV64.Mixed.State}
    (reached : ReachedM E Person.ConvHot.imgR fullDom initial s)
    (pc : s.integer.pc = 0x89f40#64) (callback : s.integer.reg 12 = 0x8b8f4#64)
    (live : s.integer.exit = none) (alignedSp : aligned (s.integer.reg Reg.sp) 8) :
    ∃ v, ReachedM E Person.ConvHot.imgR fullDom initial v ∧ v.integer.pc = 0x8b8fc#64 ∧
      read64 v.integer.mem (v.integer.reg Reg.sp + 312) = 0x89f44#64 := by
  obtain ⟨t, call, entry, ra⟩ := final_dispatcher_call pc callback live
  let linked := {s with integer := (s.integer.setReg Reg.ra 0x89f44).setPc 0x8b8f4}
  have linkedStep : NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top s linked := by
    have f : fetchSlice s.integer.pc = some (.ordinary, 0x000600e7) := by rw [pc]; rfl
    apply final_int_step f (i := .jalr 1 12 0) rfl live (by decide)
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, pc, callback]
    rfl
  have same : t = linked := call.deterministic linkedStep
  subst t
  have entryLive : linked.integer.exit = none := by simpa [linked] using live
  have entryAligned : aligned (linked.integer.reg Reg.sp) 8 := by
    simpa [linked, show Reg.sp ≠ Reg.ra by decide] using alignedSp
  obtain ⟨u, v, first, next, endPc, _, _, saved⟩ := final_conv_saves_link entry ra entryLive entryAligned
  have middleLive : u.integer.exit = none := by
    cases next with
    | exec _ _ run _ _ => exact run
  exact ⟨v, reached.trans (.step ⟨fullDom_mem _, live⟩ (stepM_of_step call)
    (.step ⟨fullDom_mem _, entryLive⟩ (stepM_of_step first)
      (.step ⟨fullDom_mem _, middleLive⟩ (stepM_of_step next) (.refl _)))), endPc, saved⟩

private theorem ret_exec {s : NoCompiler.ISA.RV64.Mixed.State} {dest : Word}
    (ra : s.integer.reg Reg.ra = dest) (align : aligned dest 2)
    (mask : dest &&& 18446744073709551614#64 = dest) :
    NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer (.jalr 0 1 0)) s =
      some {s with integer := s.integer.setPc dest} := by
  simp [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, show (1 : Reg) = Reg.ra from rfl,
    ra, align, mask, NoCompiler.ISA.RV64.State.setReg]

theorem final_return_to_dispatcher {s : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = 0x8be48#64) (ra : s.integer.reg Reg.ra = 0x89f44#64)
    (live : s.integer.exit = none) :
    NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top s
      {s with integer := s.integer.setPc 0x89f44} := by
  have fetch : Person.ConvHot.imgR.fetch s.integer.pc = some (.ordinary, 0x00008067) := by
    rw [pc]
    exact final_fetch (by rfl)
  exact .exec (op := .integer (.jalr 0 1 0)) fetch rfl live
    (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top (.jalr 0 1 0) s.integer (by decide)) (ret_exec ra (by decide) (by decide))

/-- The local relational handoff at the indirect return. It uses the link
established by the caller invariant and transports the checked register view
to the actual dispatcher instruction. -/
theorem paired_return_to_dispatcher {Z : Word → Prop} {l r : NoCompiler.ISA.RV64.Mixed.State}
    (pc : l.integer.pc = 0x8be48#64) (link : l.integer.reg Reg.ra = 0x89f44#64)
    (live : l.integer.exit = none) (agree : AgV (vAt Kdead 0x8be48) Z l r) :
    let l' := {l with integer := l.integer.setPc 0x89f44}
    let r' := {r with integer := r.integer.setPc 0x89f44}
    NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top l l' ∧
      NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top r r' ∧
      AgV (vAt dispatcherMap 0x89f44) Z l' r' := by
  let l' := {l with integer := l.integer.setPc 0x89f44}
  let r' := {r with integer := r.integer.setPc 0x89f44}
  have same : Person.ConvHot.imgR.fetch l.integer.pc = Person.Program.Original.imgL.fetch l.integer.pc := by
    rw [pc]
    exact (final_fetch (p := 0x8be48) (by rfl)).trans original_ret_word.symm
  have ret := step_transfer (final_return_to_dispatcher pc link live) same
  have raObserved : vAt Kdead 0x8be48 (some Reg.ra) = true := by
    unfold vAt
    rw [relaxedLookup]
    decide +kernel
  have raAgree : l.integer.reg Reg.ra = r.integer.reg Reg.ra := agree.reg (some Reg.ra) raObserved
  have rStep : NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top r r' :=
    final_return_to_dispatcher ((agV_pc agree).symm.trans pc) (raAgree.symm.trans link)
      ((agV_parts agree).2.2.1.symm.trans live)
  have viewCheck : vLe (vAt dispatcherMap 0x89f44) (vAt Kdead 0x8be48) = true := by
    have formula : vAt Kdead 0x8be48 =
        vAt [(0x8be48, relaxedInherited)] 0x8be48 := by
      unfold vAt
      rw [relaxedLookup]
      rfl
    have check : vLe (vAt dispatcherMap 0x89f44)
        (vAt [(0x8be48, relaxedInherited)] 0x8be48) = true := by decide +kernel
    exact (congrArg (vLe (vAt dispatcherMap 0x89f44)) formula).trans check
  exact ⟨ret, rStep,
    ⟨fun reg seen => agree.reg reg (vLe_sound viewCheck reg seen), agree.flag, agree.mem, rfl, agree.aux⟩⟩

private theorem loadLD_step {img : NoCompiler.ISA.RV64.Mixed.Image} {s : NoCompiler.ISA.RV64.Mixed.State}
    {raw : BitVec 32} {rd base : Reg} {off : BitVec 12}
    (fetch : img.fetch s.integer.pc = some (.ordinary, raw))
    (decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, raw) = some (.integer (.load .ld rd base off)))
    (live : s.integer.exit = none) (align : aligned (ea s.integer base off) 8) :
    NoCompiler.ISA.RV64.Mixed.Step img Perm.top s
      {s with integer := (s.integer.setReg rd (read64 s.integer.mem (ea s.integer base off))).setPc (s.integer.pc + 4)} := by
  apply NoCompiler.ISA.RV64.Mixed.Step.exec fetch decoded live (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top (.load .ld rd base off) s.integer (fun impossible => Instr.noConfusion impossible))
  simp [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, align, LdOp.width, loadVal, NoCompiler.ISA.RV64.Mixed.Width.bytes]
  rfl

/-- The restored link is the saved word in the ConvEval frame. A caller proof
must protect this exact slot up to the load. -/
theorem final_restore_ra {s : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = 0x8be20#64) (live : s.integer.exit = none)
    (align : aligned (ea s.integer 2 312) 8)
    (saved : read64 s.integer.mem (ea s.integer 2 312) = 0x89f44#64) :
    ∃ t, NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top s t ∧
      t.integer.pc = 0x8be24#64 ∧ t.integer.reg Reg.ra = 0x89f44#64 := by
  have fetch : Person.ConvHot.imgR.fetch s.integer.pc = some (.ordinary, 0x13813083) := by
    rw [pc]
    exact final_fetch (by rfl)
  have step := loadLD_step fetch (rd := 1) (base := 2) (off := 312) rfl live align
  refine ⟨_, step, ?_, ?_⟩
  · change s.integer.pc + 4 = 0x8be24#64
    rw [pc]
    rfl
  · change ((s.integer.setReg Reg.ra _).setPc _).reg Reg.ra = _
    rw [NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_same _ _ _ (by decide)]
    exact saved

/-- The first dispatcher instruction defines a1 from memory addressed by s0.
Thus the old a1 can differ when the load addresses and loaded words agree. -/
theorem final_dispatcher_load {s : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = 0x89f44#64) (live : s.integer.exit = none)
    (align : aligned (ea s.integer 8 24) 8) :
    ∃ t, NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top s t ∧
      t.integer.pc = 0x89f48#64 ∧ t.integer.reg Reg.a1 = read64 s.integer.mem (ea s.integer 8 24) := by
  have fetch : Person.ConvHot.imgR.fetch s.integer.pc = some (.ordinary, 0x01843583) := by
    rw [pc]
    exact final_fetch (by rfl)
  have step := loadLD_step fetch (rd := 11) (base := 8) (off := 24) rfl live align
  refine ⟨_, step, ?_, ?_⟩
  · change s.integer.pc + 4 = 0x89f48#64
    rw [pc]
    rfl
  · simp [NoCompiler.ISA.RV64.State.reg, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.upd, Reg.a1]

/-- Original and final execution agree on a1 after the dispatcher load,
provided the two loads are defined and read the same word. This premise can
come from agreement on s0 and the eight bytes of the dispatcher object. -/
theorem dispatcher_load_agrees {l r : NoCompiler.ISA.RV64.Mixed.State}
    (leftPc : l.integer.pc = 0x89f44#64) (rightPc : r.integer.pc = 0x89f44#64)
    (leftLive : l.integer.exit = none) (rightLive : r.integer.exit = none)
    (leftAlign : aligned (ea l.integer 8 24) 8) (rightAlign : aligned (ea r.integer 8 24) 8)
    (word : read64 l.integer.mem (ea l.integer 8 24) =
      read64 r.integer.mem (ea r.integer 8 24)) :
    ∃ l' r', NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top l l' ∧
      NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top r r' ∧
      l'.integer.pc = 0x89f48#64 ∧ r'.integer.pc = 0x89f48#64 ∧
      l'.integer.reg Reg.a1 = r'.integer.reg Reg.a1 := by
  have fetch : Person.Program.Original.imgL.fetch l.integer.pc = some (.ordinary, 0x01843583) := by
    rw [leftPc]
    exact original_fetch (by rfl)
  have left := loadLD_step fetch (rd := 11) (base := 8) (off := 24) rfl leftLive leftAlign
  obtain ⟨r', right, nextPc, agree⟩ := final_dispatcher_load rightPc rightLive rightAlign
  refine ⟨_, r', left, right, ?_, nextPc, ?_⟩
  · change l.integer.pc + 4 = _
    rw [leftPc]
    rfl
  · change ((l.integer.setReg Reg.a1 _).setPc _).reg Reg.a1 = _
    rw [NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_same _ _ _ (by decide), agree]
    exact word

/-- Two exact caller steps eliminate any preexisting a1 difference. The
load is justified by agreement on s0 and its eight-byte read footprint. -/
theorem paired_return_overwrites_a1 {Z : Word → Prop} {l r : NoCompiler.ISA.RV64.Mixed.State}
    (pc : l.integer.pc = 0x8be48#64) (link : l.integer.reg Reg.ra = 0x89f44#64)
    (live : l.integer.exit = none) (agree : AgV (vAt Kdead 0x8be48) Z l r)
    (align : aligned (ea l.integer 8 24) 8)
    (readable : ∀ i < 8, ¬ Z (ea l.integer 8 24 + BitVec.ofNat 64 i)) :
    ∃ l' r', Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top) (inP fullDom) l l' ∧
      Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top) (inP fullDom) r r' ∧
      l'.integer.pc = 0x89f48#64 ∧ r'.integer.pc = 0x89f48#64 ∧
      l'.integer.reg Reg.a1 = r'.integer.reg Reg.a1 := by
  let ls := {l with integer := l.integer.setPc 0x89f44}
  let rs := {r with integer := r.integer.setPc 0x89f44}
  obtain ⟨returnL, returnR, atDispatcher⟩ := paired_return_to_dispatcher pc link live agree
  have rLive : r.integer.exit = none := (agV_parts agree).2.2.1.symm.trans live
  have s0Live : vAt dispatcherMap 0x89f44 (some 8) = true := by decide +kernel
  have base : ls.integer.reg 8 = rs.integer.reg 8 := atDispatcher.reg (some 8) s0Live
  have address : ea ls.integer 8 24 = ea rs.integer 8 24 := by
    unfold ea
    rw [base]
  have addressL : ea ls.integer 8 24 = ea l.integer 8 24 := rfl
  have words : read64 ls.integer.mem (ea ls.integer 8 24) =
      read64 rs.integer.mem (ea rs.integer 8 24) := by
    rw [← address]
    unfold read64
    apply congrArg (BitVec.ofNat 64)
    apply Machine.readLE_congr
    intro i range
    exact atDispatcher.mem _ (by rw [addressL]; exact readable i range)
  have alignR : aligned (ea rs.integer 8 24) 8 := by
    rw [← address, addressL]
    exact align
  obtain ⟨lt, rt, loadL, loadR, nextL, nextR, same⟩ :=
    dispatcher_load_agrees (l := ls) (r := rs) rfl rfl live rLive align alignR words
  exact ⟨lt, rt, .step ⟨fullDom_mem _, live⟩ returnL (.step ⟨fullDom_mem _, live⟩ loadL (.refl _)),
    .step ⟨fullDom_mem _, rLive⟩ returnR (.step ⟨fullDom_mem _, rLive⟩ loadR (.refl _)),
    nextL, nextR, same⟩

/-- Under the current unrestricted environment the other target is reachable
through an actual ConvEval return instruction. The source state is supplied
by the first unmodeled startup syscall. -/
theorem other_target_reached_in_model :
    ∃ E : NoCompiler.ISA.RV64.Rel.Replacement.Context.SysEnv, ∃ s t,
      ReachedM E Person.Program.Original.imgL fullDom Person.Program.Startup.Evidence.init s ∧
      s.integer.pc = 0x8be48#64 ∧
      NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top s t ∧ t.integer.pc = 0x8f470#64 := by
  obtain ⟨atCall, path, fetch, live, _, _, unknown⟩ := Person.Program.Startup.Evidence.reaches_brk
  let forged := (atCall.integer.setReg Reg.ra 0x8f470).setPc 0x8be48
  obtain ⟨E, reached⟩ := reach_after_unmodeled_syscall (destination := forged) path fetch live unknown
  let s := {atCall with integer := forged}
  let t := {s with integer := s.integer.setPc 0x8f470}
  have ra : s.integer.reg Reg.ra = 0x8f470#64 := by
    simp [s, forged, NoCompiler.ISA.RV64.State.reg, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.upd, Reg.ra]
  exact ⟨E, s, t, reached, rfl, .exec (op := .integer (.jalr 0 1 0)) original_ret_word rfl live
    (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top (.jalr 0 1 0) s.integer (by decide)) (ret_exec ra (by decide) (by decide)), rfl⟩

#print axioms final_epilogue_dead_steps
#print axioms existing_dispatcher_coverage
#print axioms strict_contract_excludes_dispatcher
#print axioms dispatcher_return_coverage
#print axioms final_dispatcher_dead_steps
#print axioms paired_caller_prefix_step
#print axioms final_depthwise_link_words
#print axioms final_depthwise_call
#print axioms final_dispatcher_call
#print axioms final_conv_saves_link
#print axioms reached_dispatcher_saves_link
#print axioms final_return_to_dispatcher
#print axioms paired_return_to_dispatcher
#print axioms final_restore_ra
#print axioms final_dispatcher_load
#print axioms dispatcher_load_agrees
#print axioms paired_return_overwrites_a1
#print axioms other_target_reached_in_model
end Person.Program.Caller.Evidence
