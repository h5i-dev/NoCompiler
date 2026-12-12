import Person.Program.Runtime.Memcpy.Contract
open NoCompiler.ISA.RV64.Rel

/-! # `GetTensorShape`'s calls of libc's `memcpy`

The shape model's copy through `memcpy` (`Person.Program.Runtime.Memcpy.Contract`): the copy
reaches libc's real return with the stack restored and the ConvEval save window intact, the
epilogue, the empty copy, and the call at its site. -/

namespace Person.Program.Runtime.Memcpy
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open NoCompiler.ISA.RV64.Rel.MixedBlock
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
open Person.Program.Tensor.EvalFrame (isMemcpyPC isMemcpyPC_sound MemcpyPC memcpy_process_run)
set_option maxHeartbeats 250000

set_option maxHeartbeats 75000

/-- A permission-checked GetTensorShape copy reaches libc's real return
with the stack restored and the ConvEval save window intact. -/
theorem shape_memcpy_window_of_run {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s : State} {entry done : NoCompiler.Deployment.Linux.Config OS} {offset : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : Person.Program.Caller.Provenance.ShapeMemcpyEntry s entry.cpu.integer)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset)
    (length : offset + 4 + (entry.cpu.integer.reg 12).toNat ≤ 304)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      entry.cpu.integer.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (entry.cpu.integer.reg 2 - 48)).toNat ∧
      (entry.cpu.integer.reg 12).toNat ≤ (x - entry.cpu.integer.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => MemcpyBodyPC c.cpu) entry done) :
    done.cpu.integer.pc = 0xc9ab0 ∧ done.cpu.integer.reg 2 = s.reg 2 - 16 ∧
      ∀ i < 16, done.cpu.integer.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
        s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) := by
  obtain ⟨pc, sp, frame⟩ := libc_memcpy_process_frame image prepared.pc prepared.live table run
  refine ⟨pc, sp.trans prepared.sp, ?_⟩
  intro i hi
  let x := s.reg 2 + 304 + BitVec.ofNat 64 i
  have index : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  have off : (BitVec.ofNat 64 offset).toNat = offset := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64)]
  have untouched : ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint entry.cpu.integer x := by
    unfold Person.Program.Tensor.EvalFrame.memcpyWriteFootprint
    rw [prepared.sp, prepared.dst, output]
    unfold x
    intro footprint
    rcases footprint with stack | record
    · bv_omega
    · bv_omega
  refine (frame x untouched).trans (prepared.mem x ?_ ?_)
  · unfold x
    bv_omega
  · rw [output]
    unfold x
    bv_omega

#print axioms shape_memcpy_window_of_run


/-- The actual shape copy returns to GetTensorShape's linked continuation,
after restoring its stack and preserving ConvEval's saved caller registers. -/
theorem shape_memcpy_return_of_run {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s : State} {entry done resumed : NoCompiler.Deployment.Linux.Config OS} {offset : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : Person.Program.Caller.Provenance.ShapeMemcpyEntry s entry.cpu.integer)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset)
    (length : offset + 4 + (entry.cpu.integer.reg 12).toNat ≤ 304)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      entry.cpu.integer.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (entry.cpu.integer.reg 2 - 48)).toNat ∧
      (entry.cpu.integer.reg 12).toNat ≤ (x - entry.cpu.integer.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => MemcpyBodyPC c.cpu) entry done)
    (returnStep : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) done resumed) :
    resumed.cpu.integer.pc = 0x909f8 ∧ resumed.cpu.integer.exit = none ∧
      resumed.cpu.integer.reg 2 = s.reg 2 - 16 ∧
      loadVal .ld resumed.cpu.integer.mem (s.reg 2 - 8) = s.reg 1 ∧
      (∀ i < 16, resumed.cpu.integer.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
        s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i)) ∧
      (∀ x, 64 ≤ (x - (s.reg 2 - 64)).toNat →
        4 + (entry.cpu.integer.reg 12).toNat ≤ (x - s.reg 10).toNat →
        resumed.cpu.integer.mem x = s.mem x) := by
  obtain ⟨pc, _, footprint, saved⟩ := libc_memcpy_contract image prepared.pc prepared.live table
    (memcpy_process_run image supportsBody run)
  have separate : ∀ i < 8, (entry.cpu.integer.reg 12).toNat ≤
      (entry.cpu.integer.reg 2 - 8 + BitVec.ofNat 64 i - entry.cpu.integer.reg 10).toNat := by
    intro i hi
    have index : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have off : (BitVec.ofNat 64 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
    rw [prepared.sp, prepared.dst, output]
    bv_omega
  have link := (saved separate).trans prepared.link
  have retPC : Person.Program.Tensor.EvalFrame.MemcpyPC (0xc9ab0 : Word) :=
    Person.Program.Tensor.EvalFrame.isMemcpyPC_sound (by decide +kernel)
  have atReturn : Person.Program.Tensor.EvalFrame.MemcpyPC done.cpu.integer.pc := pc.symm ▸ retPC
  have step := Person.Program.Tensor.EvalFrame.memcpy_hardware image atReturn returnStep
  have next : resumed.cpu.integer = done.cpu.integer.setPc 0x909f8 :=
    helper_return image (Or.inr (Or.inr pc)) link
    (by decide) (by decide) step
  have sameMem : resumed.cpu.integer.mem = done.cpu.integer.mem := by
    simpa only [State.setPc_mem] using (congrArg State.mem next)
  have sameSp : resumed.cpu.integer.reg 2 = done.cpu.integer.reg 2 := by
    simpa only [State.setPc_reg] using (congrArg (fun x : State => x.reg 2) next)
  obtain ⟨_, sp, savedWindow⟩ := shape_memcpy_window_of_run image prepared output length table run
  refine ⟨congrArg State.pc next, ?_, sameSp.trans sp, ?_, ?_, ?_⟩
  · have inherited : resumed.cpu.integer.exit = done.cpu.integer.exit := by
      simpa only [State.setPc_exit] using (congrArg State.exit next)
    rw [inherited]
    cases step with | exec _ _ alive _ _ => exact alive
  · have full (i : Nat) (hi : i < 8) :
        4 ≤ (s.reg 2 - 8 + BitVec.ofNat 64 i - s.reg 10).toNat ∧
        ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint entry.cpu.integer (s.reg 2 - 8 + BitVec.ofNat 64 i) := by
      have index : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
      have off : (BitVec.ofNat 64 offset).toNat = offset := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
      unfold Person.Program.Tensor.EvalFrame.memcpyWriteFootprint
      rw [prepared.sp, prepared.dst, output]
      exact ⟨by bv_omega, by intro h; rcases h with h | h <;> bv_omega⟩
    have eqRead : loadVal .ld done.cpu.integer.mem (s.reg 2 - 8) =
        loadVal .ld entry.cpu.integer.mem (s.reg 2 - 8) :=
      loadVal_congr .ld (readLE_congr fun i hi => footprint _ (full i hi).2)
    exact (congrArg (fun m => loadVal .ld m (s.reg 2 - 8)) sameMem).trans
      (eqRead.trans (prepared.savedLink (fun i hi => (full i hi).1)))
  · intro i hi
    exact (congrFun sameMem (s.reg 2 + 304 + BitVec.ofNat 64 i)).trans (savedWindow i hi)
  · intro x offStack offOutput
    have callerScratch : 16 ≤ (x - (s.reg 2 - 16)).toNat := by
      have base : s.reg 2 - 16 = (s.reg 2 - 64) + BitVec.ofNat 64 48 := by bv_omega
      rw [base]
      exact limitWord (index := 48) (size := 16) (bound := 64) (by decide) (by decide) offStack
    have nestedScratch : entry.cpu.integer.reg 2 - 48 = s.reg 2 - 64 :=
      (congrArg (· - (48 : Word)) prepared.sp).trans (BitVec.sub_sub _ _ _)
    have callerRecord : (entry.cpu.integer.reg 12).toNat ≤ (x - entry.cpu.integer.reg 10).toNat := by
      rw [prepared.dst]
      exact limitWord (index := 4) (size := (entry.cpu.integer.reg 12).toNat)
        (bound := 4 + (entry.cpu.integer.reg 12).toNat) (by omega) (by omega) offOutput
    have outside : ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint entry.cpu.integer x := by
      unfold Person.Program.Tensor.EvalFrame.memcpyWriteFootprint
      rw [nestedScratch]
      intro h
      rcases h with h | h <;> omega
    exact (congrFun sameMem x).trans
      ((footprint x outside).trans (prepared.mem x callerScratch (by omega)))

#print axioms shape_memcpy_return_of_run

/-- Typed call capabilities discharge separation from the immutable dispatch
table when the stack and copy destination are writable and that table is
read-only in the current process mapping. -/
theorem wordcopy_table_of_permissions {P : Perm} {s : State}
    (initial : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.mem x = (Person.Program.Original.elfL.byte x).getD 0)
    (readOnly : ∀ j < 32, ¬ P.writable ((0x7d460 : Word) + BitVec.ofNat 64 j))
    (scratch : P.canWrite (s.reg 2 - 48) 48)
    (destination : P.canWrite (s.reg 10) (s.reg 12).toNat) :
    ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (s.reg 2 - 48)).toNat ∧ (s.reg 12).toNat ≤ (x - s.reg 10).toNat := by
  intro j hj
  let x := (0x7d460 : Word) + BitVec.ofNat 64 j
  have outside (a : Word) (len : Nat) (writes : P.canWrite a len) :
      len ≤ (x - a).toNat := by
    apply Nat.le_of_not_gt
    intro smaller
    have byte : P.writable (a + BitVec.ofNat 64 (x-a).toNat) := writes _ smaller
    have atByte : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    rw [atByte] at byte
    exact readOnly j hj byte
  exact ⟨initial j hj, outside _ _ scratch, outside _ _ destination⟩

#print axioms wordcopy_table_of_permissions

private def shapeResume : List Row :=
  [⟨0x909f8, (.ordinary, 0x00813083)⟩, ⟨0x909fc, (.ordinary, 0x01010113)⟩]

def ShapeResumePC (s : NoCompiler.ISA.RV64.Mixed.State) : Prop := s.integer.pc ∈ shapeResume.map Row.pc

private theorem shape_no_syscall {img : NoCompiler.ISA.RV64.Mixed.Image} {s : NoCompiler.ISA.RV64.Mixed.State}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (inside : s.integer.pc ∈ shapeResume.map Row.pc) :
    img.fetch s.integer.pc ≠ some (.ordinary, 0x00000073) := by
  have plan : checked img.fetch 0x90a00 shapeResume = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  have pc : s.integer.pc = 0x909f8 ∨ s.integer.pc = 0x909fc := by
    simpa [shapeResume] using inside
  simp only [shapeResume, checked, Bool.and_eq_true, beq_iff_eq] at plan
  rcases pc with pc | pc
  · rw [pc, plan.1.1]
    decide
  · rw [pc, plan.2.1.1]
    decide

private theorem shape_prefix_hw {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ShapeResumePC c.cpu) s t) :
    RegionRun img Perm.top shapeResume s.cpu t.cpu := by
  induction run with
  | done outside => exact .done outside
  | step inside edge _ ih =>
    exact .step inside (NoCompiler.Deployment.Linux.hardware_projection (shape_no_syscall image inside) edge).1 ih

private theorem shape_return_step {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State}
    {link : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (here : s.integer.pc = 0x90a00 ∨ s.integer.pc = 0x90a10)
    (ra : s.integer.reg 1 = link)
    (linkOk : aligned link 2) (even : link &&& ~~~1 = link)
    (step : NoCompiler.ISA.RV64.Mixed.Step img P s t) :
    t.integer = s.integer.setPc link := by
  have old : Person.Program.Original.imgL.fetch s.integer.pc = some (.ordinary, 0x00008067) := by
    rw [Person.Program.Original.fetchL]
    rcases here with eq | eq <;> rw [eq] <;> decide +kernel
  have zones : ¬ Person.ConvHot.Dc.mem s.integer.pc ∧ ¬ Person.ConvHot.Dq.mem s.integer.pc := by
    rcases here with eq | eq <;> rw [eq] <;> decide
  have bound : img.fetch s.integer.pc = some (.ordinary, 0x00008067) := by
    rcases image with rfl | rfl
    · exact old
    · exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans old
  have decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00008067) = some (.integer (.jalr 0 1 0)) := by decide
  have effect := execInteger_of_bound bound decoded step
  simp only [NoCompiler.ISA.RV64.Mixed.execInteger, ra, NoCompiler.ISA.RV64.Lowering.setReg_zero] at effect
  change (if aligned ((link + (0 : Word)) &&& ~~~1) 2
    then some (s.integer.setPc ((link + (0 : Word)) &&& ~~~1)) else none) = some t.integer at effect
  have zero : link + (0 : Word) = link := BitVec.add_zero _
  rw [zero, even, ite_eq_left linkOk] at effect
  exact (Option.some.inj effect).symm

private theorem shape_epilogue_endpoint {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s done : NoCompiler.Deployment.Linux.Config OS} {link : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909f8)
    (saved : loadVal .ld s.cpu.integer.mem (s.cpu.integer.reg 2 + 8) = link)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ShapeResumePC c.cpu) s done) :
    done.cpu.integer.pc = 0x90a00 ∧ done.cpu.integer.reg 1 = link ∧
      done.cpu.integer.reg 2 = s.cpu.integer.reg 2 + 16 ∧ done.cpu.integer.mem = s.cpu.integer.mem := by
  have entry : ShapeResumePC s.cpu := by
    unfold ShapeResumePC
    rw [pc]
    decide +kernel
  have initial := shape_prefix_hw image run
  obtain ⟨a, load, rest⟩ := take_region_step initial entry
  have aEq : a.integer = (s.cpu.integer.setReg 1 link).setPc 0x909fc := by
    have left : Person.Program.Original.imgL.fetch s.cpu.integer.pc = some (.ordinary, 0x00813083) := by
      rw [pc, Person.Program.Original.fetchL]
      decide +kernel
    have fetched : img.fetch s.cpu.integer.pc = some (.ordinary, 0x00813083) := by
      rcases image with rfl | rfl
      · exact left
      · rw [pc] at left ⊢
        exact (Person.ConvHot.hfetch _ (by decide) (by decide)).symm.trans left
    have effect := execInteger_of_bound fetched
      (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00813083) =
        some (.integer (.load .ld 1 2 8)) by decide) load
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec] at effect
    split at effect
    · rename_i align
      have loaded : loadVal .ld s.cpu.integer.mem (ea s.cpu.integer 2 8) = link := saved
      simp only [Option.map_some, loaded, pc] at effect
      exact (Option.some.inj effect).symm
    · cases effect
  have aPc : a.integer.pc = 0x909fc := by rw [aEq]; rfl
  have inside : ShapeResumePC a := by unfold ShapeResumePC; rw [aPc]; decide +kernel
  obtain ⟨b, pop, tail⟩ := take_region_step rest inside
  have bEq : b.integer = (a.integer.setReg 2 (a.integer.reg 2 + 16)).setPc 0x90a00 := by
    have left : Person.Program.Original.imgL.fetch a.integer.pc = some (.ordinary, 0x01010113) := by
      rw [aPc, Person.Program.Original.fetchL]
      decide +kernel
    have fetched : img.fetch a.integer.pc = some (.ordinary, 0x01010113) := by
      rcases image with rfl | rfl
      · exact left
      · rw [aPc] at left ⊢
        exact (Person.ConvHot.hfetch _ (by decide) (by decide)).symm.trans left
    have effect := execInteger_of_bound fetched
      (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x01010113) =
        some (.integer (.iop .addi 2 2 16)) by decide) pop
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, Option.map_some, aPc] at effect
    exact (Option.some.inj effect).symm
  have bPc : b.integer.pc = 0x90a00 := by rw [bEq]; rfl
  have final : done.cpu = b := ended_run tail (by rw [bPc]; decide +kernel)
  have stop : done.cpu.integer.pc = 0x90a00 := by rw [final, bPc]
  have ra : done.cpu.integer.reg 1 = link := by
    rw [final, bEq, State.setPc_reg, State.reg_setReg_other _ 2 _ 1 (by decide),
      aEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  have sp : done.cpu.integer.reg 2 = s.cpu.integer.reg 2 + 16 := by
    rw [final, bEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide),
      aEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide)]
  have mem : done.cpu.integer.mem = s.cpu.integer.mem := by
    rw [final, bEq, State.setPc_mem, State.setReg_mem, aEq, State.setPc_mem, State.setReg_mem]
  exact ⟨stop, ra, sp, mem⟩

/-- Validate GetTensorShape's own epilogue, including restoration of its
caller's exact saved link and its caller's stack pointer. -/
theorem shape_epilogue_of_run {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s done returned : NoCompiler.Deployment.Linux.Config OS} {link : Word}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909f8) (_live : s.cpu.integer.exit = none)
    (saved : loadVal .ld s.cpu.integer.mem (s.cpu.integer.reg 2 + 8) = link)
    (linkOk : aligned link 2) (even : link &&& ~~~1 = link)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ShapeResumePC c.cpu) s done)
    (returnStep : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) done returned) :
    returned.cpu.integer.pc = link ∧ returned.cpu.integer.exit = none ∧
      returned.cpu.integer.reg 2 = s.cpu.integer.reg 2 + 16 ∧ returned.cpu.integer.mem = s.cpu.integer.mem := by
  obtain ⟨stop, ra, sp, mem⟩ := shape_epilogue_endpoint image pc saved run
  have notSys : img.fetch done.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    have original : Person.Program.Original.imgL.fetch 0x90a00 = some (.ordinary, 0x00008067) := by
      rw [Person.Program.Original.fetchL]
      decide +kernel
    rw [stop]
    rcases image with rfl | rfl
    · rw [original]
      decide
    · rw [← Person.ConvHot.hfetch _ (by decide) (by decide), original]
      decide
  have step := (NoCompiler.Deployment.Linux.hardware_projection notSys returnStep).1
  have next := shape_return_step image (Or.inl stop) ra linkOk even step
  refine ⟨by rw [next]; rfl, ?_, by rw [next, State.setPc_reg, sp], by rw [next, State.setPc_mem, mem]⟩
  rw [next, State.setPc_exit]
  cases step with | exec _ _ alive _ _ => exact alive

#print axioms shape_epilogue_of_run

/-- The linked non-null GetTensorShape path returns to its own caller.
Both nested return edges are actual Linux transitions. -/
theorem shape_copy_and_return {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s : State} {entry done resumed beforeRet returned : NoCompiler.Deployment.Linux.Config OS} {offset : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : Person.Program.Caller.Provenance.ShapeMemcpyEntry s entry.cpu.integer)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset)
    (length : offset + 4 + (entry.cpu.integer.reg 12).toNat ≤ 304)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      entry.cpu.integer.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (entry.cpu.integer.reg 2 - 48)).toNat ∧
      (entry.cpu.integer.reg 12).toNat ≤ (x - entry.cpu.integer.reg 10).toNat)
    (copy : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => MemcpyBodyPC c.cpu) entry done)
    (returnCopy : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) done resumed)
    (restore : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ShapeResumePC c.cpu) resumed beforeRet)
    (returnShape : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) beforeRet returned)
    (link : aligned (s.reg 1) 2) (unmasked : s.reg 1 &&& ~~~1 = s.reg 1) :
    returned.cpu.integer.pc = s.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow s returned.cpu.integer ∧
      (∀ x, 64 ≤ (x - (s.reg 2 - 64)).toNat →
        4 + (entry.cpu.integer.reg 12).toNat ≤ (x - s.reg 10).toNat →
        returned.cpu.integer.mem x = s.mem x) := by
  obtain ⟨pc, live, stack, sent, window, footprint⟩ :=
    shape_memcpy_return_of_run image prepared output length table copy returnCopy
  have atLink : loadVal .ld resumed.cpu.integer.mem (resumed.cpu.integer.reg 2 + 8) = s.reg 1 := by
    have eq : resumed.cpu.integer.reg 2 + 8 = s.reg 2 - 8 := by
      rw [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show -(16 : Word) + 8 = -(8 : Word) by decide]
      exact (BitVec.sub_eq_add_neg _ _).symm
    exact (congrArg (loadVal .ld resumed.cpu.integer.mem) eq).trans sent
  obtain ⟨finish, active, sp, mem⟩ := shape_epilogue_of_run image pc live atLink link unmasked restore returnShape
  refine ⟨finish, active, ⟨?_, ?_⟩, ?_⟩
  · rw [sp, stack, BitVec.sub_add_cancel]
  · intro i hi
    rw [mem, window i hi]
  · intro x stack dest
    rw [mem, footprint x stack dest]

theorem shape_length_fits {s t : State} {offset : Nat} {dims count : Word}
    (prepared : Person.Program.Caller.Provenance.ShapeMemcpyEntry s t)
    (pointer : loadVal .ld s.mem (s.reg 11 + 8) = dims)
    (length : loadVal .lw s.mem dims = count)
    (pointerOutside : ∀ i < 8, 8 ≤ (s.reg 11 + 8 + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat)
    (lengthOutside : ∀ i < 4, 8 ≤ (dims + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat)
    (rank : count.toNat ≤ 27) (outputOffset : offset ≤ 192) :
    offset + 4 + (t.reg 12).toNat ≤ 304 := by
  rw [prepared.length_of_dims pointer length pointerOutside lengthOutside, BitVec.toNat_mul]
  change offset + 4 + (4 * count.toNat) % 2^64 ≤ 304
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms shape_copy_and_return
#print axioms shape_length_fits

/-- The null-tensor or null-dimensions branch has already performed its
zero-size header store and restored the stack at the checked prefix cut. -/
theorem shape_empty_return_effect {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s : State} {beforeRet returned : NoCompiler.Deployment.Linux.Config OS} {offset : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : Person.Program.Caller.Provenance.ShapePrep s beforeRet.cpu.integer)
    (pc : beforeRet.cpu.integer.pc = 0x90a10)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset) (size : offset ≤ 192)
    (ret : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) beforeRet returned)
    (link : aligned (s.reg 1) 2) (unmasked : s.reg 1 &&& ~~~1 = s.reg 1) :
    returned.cpu.integer.pc = s.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow s returned.cpu.integer ∧
      (∀ x, 16 ≤ (x - (s.reg 2 - 16)).toNat →
        4 ≤ (x - s.reg 10).toNat → returned.cpu.integer.mem x = s.mem x) := by
  have header : ∀ i < 8, 4 ≤ (s.reg 2 - 8 + BitVec.ofNat 64 i - s.reg 10).toNat := by
    intro i hi
    have index : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have off : (BitVec.ofNat 64 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
    rw [output]
    bv_omega
  have pins : beforeRet.cpu.integer.reg 1 = s.reg 1 ∧ beforeRet.cpu.integer.reg 2 = s.reg 2 := by
    rcases prepared.next with ⟨_, _, stack, saved⟩ | copying
    · exact ⟨saved header, stack⟩
    · exact False.elim ((by decide : (0x90a10 : Word) ≠ 0x909f4) (pc.symm.trans copying.pc))
  have source : Person.Program.Original.imgL.fetch 0x90a10 = some (.ordinary, 0x00008067) := by
    rw [Person.Program.Original.fetchL]
    decide +kernel
  have notSys : img.fetch beforeRet.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [pc]
    rcases image with rfl | rfl
    · rw [source]
      decide
    · rw [← Person.ConvHot.hfetch _ (by decide) (by decide), source]
      decide
  have step := (NoCompiler.Deployment.Linux.hardware_projection notSys ret).1
  have next := shape_return_step image (Or.inr pc) pins.1 link unmasked step
  refine ⟨by rw [next]; rfl, ?_, ⟨by rw [next, State.setPc_reg, pins.2], ?_⟩, ?_⟩
  · rw [next, State.setPc_exit]
    cases step with | exec _ _ alive _ _ => exact alive
  · intro i hi
    rw [next, State.setPc_mem]
    have index : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have off : (BitVec.ofNat 64 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
    apply prepared.frame
    · bv_omega
    · rw [output]
      bv_omega

  · intro x farStack farOutput
    rw [next, State.setPc_mem]
    exact prepared.frame x farStack farOutput

theorem shape_empty_return_of_run {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s : State} {beforeRet returned : NoCompiler.Deployment.Linux.Config OS} {offset : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : Person.Program.Caller.Provenance.ShapePrep s beforeRet.cpu.integer)
    (pc : beforeRet.cpu.integer.pc = 0x90a10)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset) (size : offset ≤ 192)
    (ret : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) beforeRet returned)
    (link : aligned (s.reg 1) 2) (unmasked : s.reg 1 &&& ~~~1 = s.reg 1) :
    returned.cpu.integer.pc = s.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow s returned.cpu.integer := by
  obtain ⟨done, alive, before, _⟩ :=
    shape_empty_return_effect image prepared pc output size ret link unmasked
  exact ⟨done, alive, before⟩

#print axioms shape_empty_return_of_run

/-- All internal states of GetTensorShape and its single verified libc call.
Returning to a caller outside this domain ends the run immediately. -/
def ShapeCallPC (s : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  inDom Person.Program.Caller.Plans.ShapeEnter.domain s.integer ∨ s.integer.pc = 0x909f4 ∨
    MemcpyBodyPC s ∨ s.integer.pc = 0xc9ab0 ∨ ShapeResumePC s ∨
    s.integer.pc = 0x90a00 ∨ s.integer.pc = 0x90a10

set_option maxHeartbeats 350000 in
/-- A complete actual GetTensorShape run returns to the linked ConvEval
continuation, preserving its save slots. The runtime heap facts needed for
this are the footprint bound on the shape payload and the readonly libc table. -/
theorem shape_call_effect {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {offset : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909c8) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outside : ∀ u : NoCompiler.ISA.RV64.Mixed.State, u.integer.pc = s.cpu.integer.reg 1 → ¬ ShapeCallPC u)
    (output : s.cpu.integer.reg 10 = s.cpu.integer.reg 2 + BitVec.ofNat 64 offset)
    (size : offset ≤ 192)
    (metadata : ∀ u, Person.Program.Caller.Provenance.ShapeMemcpyEntry s.cpu.integer u →
      offset + 4 + (u.reg 12).toNat ≤ 304)
    (table : ∀ u, Person.Program.Caller.Provenance.ShapeMemcpyEntry s.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ShapeCallPC c.cpu) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ t.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow s.cpu.integer t.cpu.integer ∧
      (∀ x, 368 ≤ (x - (s.cpu.integer.reg 2 - 64)).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  have wideOutput (x : Word) (outside : 368 ≤ (x - (s.cpu.integer.reg 2 - 64)).toNat) :
      304 - offset ≤ (x - s.cpu.integer.reg 10).toNat := by
    have small : (BitVec.ofNat 64 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
    rw [output]
    have address : x - (s.cpu.integer.reg 2 + BitVec.ofNat 64 offset) =
        x - (s.cpu.integer.reg 2 - 64) - 64 - BitVec.ofNat 64 offset := by bv_omega
    rw [address]
    bv_omega
  have half : aligned (s.cpu.integer.reg 1) 2 := by
    unfold aligned at *
    omega
  have unmasked : s.cpu.integer.reg 1 &&& ~~~1 = s.cpu.integer.reg 1 :=
    NoCompiler.Rel.and_not_one_of_aligned link
  obtain ⟨a, setup, rest⟩ := split_run (D := fun c : NoCompiler.Deployment.Linux.Config OS =>
    inDom Person.Program.Caller.Plans.ShapeEnter.domain c.cpu.integer) (fun _ q => Or.inl q) run
  have ready := Person.Program.Caller.Provenance.shape_prepare_process image pc live link setup
  rcases ready.next with empty | copying
  · obtain ⟨returned, ending, tail⟩ := take_region_step rest
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr empty.1))))))
    obtain ⟨whereTo, alive, window, frame⟩ := shape_empty_return_effect image ready empty.1 output size ending half unmasked
    have final := ended_run tail (outside _ whereTo)
    refine final.symm ▸ ⟨whereTo, alive, window, ?_⟩
    intro x far
    apply frame
    · have addr : x - (s.cpu.integer.reg 2 - 16) = x - (s.cpu.integer.reg 2 - 64) - 48 := by bv_omega
      rw [addr]
      bv_omega
    · have right := wideOutput x far
      omega
  · obtain ⟨entry, call, beforeCopy⟩ := take_region_step rest (Or.inr (Or.inl copying.pc))
    have noSys : img.fetch a.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
      have orig : Person.Program.Original.imgL.fetch 0x909f4 = some (.ordinary, 0x038080e7) := by
        rw [Person.Program.Original.fetchL]
        decide +kernel
      rw [copying.pc]
      rcases image with rfl | rfl
      · rw [orig]
        decide
      · rw [← Person.ConvHot.hfetch _ (by decide) (by decide), orig]
        decide
    have prepared := Person.Program.Caller.Provenance.shape_enter_memcpy image copying ready.frame
      (NoCompiler.Deployment.Linux.hardware_projection noSys call).1
    obtain ⟨done, copy, beforeReturn⟩ := split_run (D := fun c : NoCompiler.Deployment.Linux.Config OS => MemcpyBodyPC c.cpu)
      (fun _ q => Or.inr (Or.inr (Or.inl q))) beforeCopy
    obtain ⟨donePC, _, _⟩ :=
      libc_memcpy_process_frame image prepared.pc prepared.live (table _ prepared) copy
    obtain ⟨resumed, returnCopy, beforeRestore⟩ := take_region_step beforeReturn
      (Or.inr (Or.inr (Or.inr (Or.inl donePC))))
    obtain ⟨beforeRet, restore, beforeShapeRet⟩ := split_run
      (D := fun c : NoCompiler.Deployment.Linux.Config OS => ShapeResumePC c.cpu)
      (fun _ q => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl q))))) beforeRestore
    obtain ⟨restorePC, _, restoreSp, saved, _, _⟩ :=
      shape_memcpy_return_of_run image prepared output (metadata _ prepared) (table _ prepared)
        copy returnCopy
    have atLink : loadVal .ld resumed.cpu.integer.mem (resumed.cpu.integer.reg 2 + 8) =
        s.cpu.integer.reg 1 := by
      have address : resumed.cpu.integer.reg 2 + 8 = s.cpu.integer.reg 2 - 8 := by
        rw [restoreSp, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          show -(16 : Word) + 8 = -(8 : Word) by decide]
        exact (BitVec.sub_eq_add_neg _ _).symm
      exact (congrArg (loadVal .ld resumed.cpu.integer.mem) address).trans saved
    obtain ⟨returnPC, _, _, _⟩ := shape_epilogue_endpoint image restorePC atLink restore
    obtain ⟨returned, returnShape, tail⟩ := take_region_step beforeShapeRet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl returnPC))))))
    obtain ⟨whereTo, alive, window, frame⟩ := shape_copy_and_return image prepared output
      (metadata _ prepared) (table _ prepared) copy returnCopy restore returnShape half unmasked
    have final := ended_run tail (outside _ whereTo)
    refine final.symm ▸ ⟨whereTo, alive, window, ?_⟩
    intro x far
    apply frame x (Nat.le_trans (by decide) far)
    have bounded := metadata _ prepared
    have right := wideOutput x far
    omega

theorem shape_call_of_run {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {offset : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909c8) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outside : ∀ u : NoCompiler.ISA.RV64.Mixed.State, u.integer.pc = s.cpu.integer.reg 1 → ¬ ShapeCallPC u)
    (output : s.cpu.integer.reg 10 = s.cpu.integer.reg 2 + BitVec.ofNat 64 offset)
    (size : offset ≤ 192)
    (metadata : ∀ u, Person.Program.Caller.Provenance.ShapeMemcpyEntry s.cpu.integer u →
      offset + 4 + (u.reg 12).toNat ≤ 304)
    (table : ∀ u, Person.Program.Caller.Provenance.ShapeMemcpyEntry s.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ShapeCallPC c.cpu) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ t.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow s.cpu.integer t.cpu.integer := by
  obtain ⟨done, alive, window, _⟩ := shape_call_effect image pc live link outside output size metadata table run
  exact ⟨done, alive, window⟩

#print axioms shape_call_effect

#print axioms shape_call_of_run

open Person.Program.Caller.Provenance Person.Program.Caller.Plans in
private def shapeCallSiteCheck (call : HelperCall) : Bool :=
  let pc := call.code.base + BitVec.ofNat 64 (4 * call.code.words.size)
  decide (call.outputOffset ≤ 192 ∧ aligned pc 4 ∧
    ¬ ShapeEnter.domain.mem pc ∧ pc ≠ 0x909f4 ∧ isMemcpyPC pc = false ∧
    pc ≠ 0xc9ab0 ∧ pc ∉ shapeResume.map Row.pc ∧ pc ≠ 0x90a00 ∧ pc ≠ 0x90a10)

open Person.Program.Caller.Provenance Person.Program.Caller.Plans in
private theorem shapeCallSitesChecked : helperCalls.all shapeCallSiteCheck = true := by decide +kernel

open Person.Program.Caller.Provenance Person.Program.Caller.Plans in
/-- Use the checked direct call's record and return link to discharge all
address constraints on the complete Linux GetTensorShape contract. -/
theorem shape_call_at_site_effect {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {caller : State} {entry returned : NoCompiler.Deployment.Linux.Config OS} {call : HelperCall}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (site : call ∈ helperCalls) (target : call.target = 0x909c8)
    (link : HelperEntry call caller entry.cpu.integer)
    (metadata : ∀ u, ShapeMemcpyEntry entry.cpu.integer u →
      call.outputOffset + 4 + (u.reg 12).toNat ≤ 304)
    (table : ∀ u, ShapeMemcpyEntry entry.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ShapeCallPC c.cpu) entry returned) :
    returned.cpu.integer.pc = entry.cpu.integer.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow caller returned.cpu.integer ∧
      (∀ x, 368 ≤ (x - (caller.reg 2 - 64)).toNat → returned.cpu.integer.mem x = caller.mem x) := by
  have facts := List.all_eq_true.mp shapeCallSitesChecked _ site
  simp only [shapeCallSiteCheck, decide_eq_true_eq] at facts
  obtain ⟨size, alignedLink, notPrep, notEntry, notMemcpy, notMemcpyEnd, notRestore, notRet, notNull⟩ := facts
  have outside (u : NoCompiler.ISA.RV64.Mixed.State) (pc : u.integer.pc = entry.cpu.integer.reg 1) :
      ¬ ShapeCallPC u := by
    have actual := pc.trans link.link
    intro active
    rcases active with prep | start | copy | copyEnd | resume | ret | empty
    · exact notPrep (actual ▸ prep.1)
    · exact notEntry (actual.symm.trans start)
    · have member : isMemcpyPC u.integer.pc = true := List.contains_iff_mem.mpr copy.1
      rw [actual, notMemcpy] at member
      contradiction
    · exact notMemcpyEnd (actual.symm.trans copyEnd)
    · unfold ShapeResumePC at resume
      exact notRestore (actual ▸ resume)
    · exact notRet (actual.symm.trans ret)
    · exact notNull (actual.symm.trans empty)
  have arg := link.args
  rw [← link.sp] at arg
  obtain ⟨ret, live, kept, frame⟩ := shape_call_effect image (link.pc.trans target) link.live
    (link.link.symm ▸ alignedLink) outside arg size metadata table run
  refine ⟨ret, live, ?_, ?_⟩
  · apply Person.Program.Tensor.EvalFrame.KeepsWindow.trans _ kept
    refine ⟨link.sp, ?_⟩
    intro i hi
    rw [link.mem]
  · intro x far
    exact (frame x (by rwa [link.sp])).trans (congrFun link.mem x)

open Person.Program.Caller.Provenance Person.Program.Caller.Plans in
theorem shape_call_at_site {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {caller : State} {entry returned : NoCompiler.Deployment.Linux.Config OS} {call : HelperCall}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (site : call ∈ helperCalls) (target : call.target = 0x909c8)
    (link : HelperEntry call caller entry.cpu.integer)
    (metadata : ∀ u, ShapeMemcpyEntry entry.cpu.integer u →
      call.outputOffset + 4 + (u.reg 12).toNat ≤ 304)
    (table : ∀ u, ShapeMemcpyEntry entry.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Program.Original.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ShapeCallPC c.cpu) entry returned) :
    returned.cpu.integer.pc = entry.cpu.integer.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow caller returned.cpu.integer := by
  obtain ⟨done, alive, window, _⟩ := shape_call_at_site_effect image site target link metadata table run
  exact ⟨done, alive, window⟩

#print axioms shape_call_at_site_effect

#print axioms shape_call_at_site

#print axioms wordcopy_keeps_regs

#print axioms wordcopy_process_frame

#print axioms unaligned_wordcopy_frame

#print axioms unaligned_entry_route

#print axioms aligned_wordcopy_frame
#print axioms aligned_dispatched_frame
#print axioms aligned_one_frame
#print axioms aligned_zero_frame
#print axioms aligned_carry_route
#print axioms aligned_carry_one_route
#print axioms aligned_selected_process_frame
#print axioms after_aligned_backedge
#print axioms aligned_dispatch_setup
#print axioms aligned_selected_frame
#print axioms aligned_entry_prep
#print axioms aligned_entry_jump
#print axioms aligned_residue_complete
#print axioms unaligned_residue_complete
#print axioms aligned_after_branch
#print axioms unaligned_after_branch
#print axioms last_word_frame
#print axioms aligned_process_body_frame
#print axioms unaligned_process_body_frame
#print axioms residue_frame

#print axioms aligned_body_frame

#print axioms unaligned_body_frame

#print axioms aligned_burst
#print axioms unaligned_burst

end Person.Program.Runtime.Memcpy
