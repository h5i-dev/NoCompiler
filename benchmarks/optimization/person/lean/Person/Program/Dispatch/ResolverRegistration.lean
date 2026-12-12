import Person.Program.Dispatch.ResolverInsert
open NoCompiler.ISA.RV64.Rel

/-! # The conv registration in the op resolver

The conv lookup's caller (`ConvLookupCaller`), the insertion guard (`conv_insert_guard`), the
resolution of each `Add` (`add_resolution`) and the conv entry from the caller's temporary
(`add_conv_from_temp`). -/

namespace Person.Program.Dispatch.ResolverRegistration
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

namespace ConvLookupCaller

def code : Code := ⟨0x836ac, #[0x0f013503#32, 0x00053603#32, 0x0f010513#32, 0x00300593#32]⟩
def domain : Dom := [(0x836ac, 16)]
private def cuts : List (Word × Nat) := [(0x836bc, 1)]

private def tree : Gen.Replay :=
  .next 0x836ac 0x0f013503 (.next 0x836b0 0x00053603 (.next 0x836b4 0x0f010513
    (.next 0x836b8 0x00300593 (.stop (some 0x836bc)))))

private theorem binding {img : NoCompiler.ISA.RV64.Mixed.Image}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) : bindB img code = true := by
  have left : bindB Person.Program.Original.imgL code = true := by rw [bindB_eq, Person.Program.Original.fetchL]; decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Program.Original.imgL.fetch), left]
    intro k hk
    have checked : (List.range code.words.size).all (fun k =>
      let p := code.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have ok := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ ok.1 ok.2).symm

private def resolver : Tm := .rop .add (.var 2) (.lit 240)
private def method : Tm := .ld .ld (.mvar 0) (.ld .ld (.mvar 0) resolver)

structure Ready (s t : State) : Prop where
  pc : t.pc = 0x836bc
  live : t.exit = none
  sp : t.reg 2 = s.reg 2
  mem : t.mem = s.mem
  resolver : t.reg 10 = s.reg 2 + 240
  tag : t.reg 11 = 3
  target : t.reg 12 = loadVal .ld s.mem (loadVal .ld s.mem (s.reg 2 + 240))

private theorem setup {s t : State} (pc : s.pc = 0x836ac) (live : s.exit = none)
    (link : aligned (s.reg 1) 4)
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) s t) : Ready s t := by
  have plan : ((play code domain cuts 4 0x836ac [] tree).getD []).all (fun o =>
      o.1.pc == some 0x836bc && Gen.get o.1 2 == .var 2 && o.1.mem == .mvar 0 &&
      Gen.get o.1 10 == resolver && Gen.get o.1 11 == .lit 3 && Gen.get o.1 12 == method) = true := by
    decide +kernel
  have rep := Gen.entrySide_rep (M := mach code) 1 s 0x836ac pc live trivial
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨u, _, result, _, tail, _⟩ := applyPlan (fun _ _ h => h)
    (full := code) (slice := code) (D := domain) (cuts := cuts) (entry := 0x836ac) (seed := [])
    (fuel := 4) (tree := tree) (by decide +kernel) rep link (by simp [Path.Holds]) n
    (Post := Ready s) (fun o member _ v represented => by
      have facts := List.all_eq_true.mp plan o member
      simp only [Bool.and_eq_true, beq_iff_eq] at facts
      obtain ⟨⟨⟨⟨⟨next, sp⟩, mem⟩, obj⟩, tag⟩, fn⟩ := facts
      have a := represented.2.2.1 2 (by decide)
      have b := represented.2.2.2.2.1
      have c := represented.2.2.1 10 (by decide)
      have d := represented.2.2.1 11 (by decide)
      have e := represented.2.2.1 12 (by decide)
      rw [sp] at a
      rw [mem] at b
      rw [obj] at c
      rw [tag] at d
      rw [fn] at e
      exact ⟨pc_of_output represented next, represented.2.1, a, b, c, d, e⟩)
  have outside : ¬ inDom domain u := fun h => (by decide : ¬ domain.mem 0x836bc) (result.pc ▸ h.1)
  have final := tail.final outside
  subst t
  exact result

def CallPC (s : State) : Prop := inDom domain s ∨ s.pc = 0x836bc

theorem call {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x836ac) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (target : loadVal .ld s.cpu.integer.mem (loadVal .ld s.cpu.integer.mem
      (s.cpu.integer.reg 2 + 240)) = Lookup.entry)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => CallPC c.cpu.integer) s t) :
    t.cpu.integer.pc = Lookup.entry ∧ t.cpu.integer.exit = none ∧ t.cpu.integer.reg 1 = 0x836c0 ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ t.cpu.integer.mem = s.cpu.integer.mem ∧
      t.cpu.integer.reg 10 = s.cpu.integer.reg 2 + 240 ∧ t.cpu.integer.reg 11 = 3 := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨a, _, body, rest, _, _⟩ := n.split (inner := fun c : NoCompiler.Deployment.Linux.Config OS => inDom domain c.cpu.integer)
    (fun _ h => Or.inl h)
  have plain := contiguous_aligned_process_run (n := 4)
    (binding image) (by decide) (by decide +kernel) body (by rw [pc]; decide)
  have ready := setup pc live link plain
  obtain ⟨b, enters, tail⟩ := take (Core.Run.ofN rest) (Or.inr ready.pc)
  have effect := ordinary_process_effect image ready.pc (raw := 0x000600e7)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x000600e7) =
      some (.integer (.jalr 1 12 0)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x836c0).setPc Lookup.entry)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, ready.pc, ready.target.trans target]; rfl) enters
  have atLookup : b.cpu.integer.pc = Lookup.entry := congrArg State.pc effect
  have outside : ¬ CallPC b.cpu.integer := by
    intro active
    rcases active with h | h
    · exact (by decide : ¬ domain.mem Lookup.entry) (atLookup ▸ h.1)
    · exact (by decide : Lookup.entry ≠ 0x836bc) (atLookup.symm.trans h)
  have final := (Core.Run.toN tail).choose_spec.final outside
  subst t
  refine ⟨atLookup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effect, State.setPc_exit, State.setReg_exit, ready.live]
  · rw [effect, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  · rw [effect, State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide), ready.sp]
  · rw [effect, State.setPc_mem, State.setReg_mem, ready.mem]
  · rw [effect, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide), ready.resolver]
  · rw [effect, State.setPc_reg, State.reg_setReg_other _ 1 _ 11 (by decide), ready.tag]

#print axioms call

end ConvLookupCaller

def ConvInsertGuardPC (s : State) : Prop :=
  s.pc ∈ ([0x836c0, 0x836ec, 0x836f0, 0x836f4] : List Word)

/-- The concrete no-match edge and the count guard reach the linked Conv2D
insertion, with the incoming count loaded as the insertion index. -/
theorem conv_insert_guard {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x836c0) (live : s.cpu.integer.exit = none)
    (null : s.cpu.integer.reg 10 = 0)
    (alignedCount : aligned (s.cpu.integer.reg 2 + 528) 4)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (bounded : n < 5)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ConvInsertGuardPC c.cpu.integer) s t) :
    t.cpu.integer.pc = AddSite.copyPC .conv2d ∧ t.cpu.integer.exit = none ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ t.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 10 = BitVec.ofNat 64 n := by
  obtain ⟨a, branch, tail⟩ := take run (by unfold ConvInsertGuardPC; rw [pc]; decide)
  have aEq := ordinary_process_effect image pc (raw := 0x02050663)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x02050663) =
      some (.integer (.branch .beq 10 0 44)) by decide) (by decide)
    (endState := s.cpu.integer.setPc 0x836ec)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, pc, State.reg_zero, null]; rfl) branch
  have aPc : a.cpu.integer.pc = 0x836ec := congrArg State.pc aEq
  have aAligned : aligned (a.cpu.integer.reg 2 + 528) 4 := by rw [aEq, State.setPc_reg]; exact alignedCount
  have aCount : loadVal .lw a.cpu.integer.mem (a.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n := by
    rw [aEq, State.setPc_reg, State.setPc_mem]
    have c : readLE s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) 4 < 2^32 :=
      Machine.readLE_lt _ _ 4
    have low : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    have raw : readLE s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) 4 = n := by
      have value := congrArg BitVec.toNat count
      change (BitVec.ofNat 64 (readLE s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) 4)).toNat =
        (BitVec.ofNat 64 n).toNat at value
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : readLE s.cpu.integer.mem
        (s.cpu.integer.reg 2 + 528) 4 < 2^64), low] at value
    change (BitVec.ofNat 32 (readLE s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) 4)).signExtend 64 = _
    rw [raw]
    have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases casesN with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨b, load, tail⟩ := take tail (by unfold ConvInsertGuardPC; rw [aPc]; decide)
  have bEq := ordinary_process_effect image aPc (raw := 0x21012503)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x21012503) =
      some (.integer (.load .lw 10 2 528)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 10 (BitVec.ofNat 64 n)).setPc 0x836f0)
    (by
      simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, aPc]
      have align : aligned (ea a.cpu.integer 2 528) LdOp.lw.width := aAligned
      rw [ite_eq_left align]
      change some ((a.cpu.integer.setReg 10
        (loadVal .lw a.cpu.integer.mem (a.cpu.integer.reg 2 + 528))).setPc 0x836f0) = _
      rw [aCount]) load
  have bPc : b.cpu.integer.pc = 0x836f0 := congrArg State.pc bEq
  obtain ⟨c, limit, tail⟩ := take tail (by unfold ConvInsertGuardPC; rw [bPc]; decide)
  have cEq := ordinary_process_effect image bPc (raw := 0x00500593)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00500593) =
      some (.integer (.iop .addi 11 0 5)) by decide) (by decide)
    (endState := (b.cpu.integer.setReg 11 5).setPc 0x836f4)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, bPc, State.reg_zero]; rfl) limit
  have cPc : c.cpu.integer.pc = 0x836f4 := congrArg State.pc cEq
  have cCount : c.cpu.integer.reg 10 = BitVec.ofNat 64 n := by
    rw [cEq, State.setPc_reg, State.reg_setReg_other _ 11 _ 10 (by decide),
      bEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  have cLimit : c.cpu.integer.reg 11 = 5 := by rw [cEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  obtain ⟨d, test, tail⟩ := take tail (by unfold ConvInsertGuardPC; rw [cPc]; decide)
  have guard : evalBr .bltu (BitVec.ofNat 64 n) 5 = true := by
    change (BitVec.ofNat 64 n).ult 5 = true
    apply BitVec.ult_iff_toNat_lt.mpr
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have dEq := ordinary_process_effect image cPc (raw := 0x02b56863)
    (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
    (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x02b56863) =
      some (.integer (.branch .bltu 10 11 48)) by decide) (by decide)
    (endState := c.cpu.integer.setPc 0x83724)
    (by simp only [NoCompiler.ISA.RV64.Mixed.execInteger, cPc, cCount, cLimit, guard]; rfl) test
  have dPc : d.cpu.integer.pc = 0x83724 := congrArg State.pc dEq
  have outside : ¬ ConvInsertGuardPC d.cpu.integer := by unfold ConvInsertGuardPC; rw [dPc]; decide
  have final := (Core.Run.toN tail).choose_spec.final outside
  subst t
  refine ⟨dPc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dEq, State.setPc_exit, cEq, State.setPc_exit, State.setReg_exit,
      bEq, State.setPc_exit, State.setReg_exit, aEq, State.setPc_exit, live]
  · rw [dEq, State.setPc_reg, cEq, State.setPc_reg, State.reg_setReg_other _ 11 _ 2 (by decide),
      bEq, State.setPc_reg, State.reg_setReg_other _ 10 _ 2 (by decide), aEq, State.setPc_reg]
  · rw [dEq, State.setPc_reg, cEq, State.setPc_reg, State.reg_setReg_other _ 11 _ 1 (by decide),
      bEq, State.setPc_reg, State.reg_setReg_other _ 10 _ 1 (by decide), aEq, State.setPc_reg]
  · rw [dEq, State.setPc_mem, cEq, State.setPc_mem, State.setReg_mem,
      bEq, State.setPc_mem, State.setReg_mem, aEq, State.setPc_mem]
  · rw [dEq, State.setPc_reg, cCount]

#print axioms conv_insert_guard

/-- Each of the five inlined builtin insertions preserves the live
resolver entry, by consuming the copy and metadata writes in one run. -/
theorem add_resolution_exact {site : AddSite} {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = site.copyPC) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (temporary : site = .conv2d → Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom (copyDomain site) c.cpu.integer ∨ inDom (Stamp.stampDomain site) c.cpu.integer) s t) :
    t.cpu.integer.pc = site.finishedPC ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) ∧
      loadVal .lw t.cpu.integer.mem (resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 n) + 40) =
        site.tag ∧
      ∀ k < n, let offset := resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 k) + 40
        loadVal .lw t.cpu.integer.mem offset = loadVal .lw s.cpu.integer.mem offset := by
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨a, _, copy, suffix, _, _⟩ := counted.split
    (inner := fun c : NoCompiler.Deployment.Linux.Config OS => inDom (copyDomain site) c.cpu.integer)
    (fun _ active => Or.inl active)
  have indexBound : (s.cpu.integer.reg 10).toNat < 5 := by
    rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    exact bound
  have pieces := copy_at_site image pc live link indexBound temporary copy
  obtain ⟨b, _, stamp, tail, _, _⟩ := suffix.split
    (inner := fun c : NoCompiler.Deployment.Linux.Config OS => inDom (Stamp.stampDomain site) c.cpu.integer)
    (fun _ active => Or.inr active)
  have result := Stamp.finish_insert_exact image pieces pieces.live (by rwa [pieces.ra]) bound index count previous stamp
  have beforeStamp : ¬ (copyDomain site).mem site.finishedPC := by cases site <;> decide
  have afterStamp : ¬ (Stamp.stampDomain site).mem site.finishedPC := by cases site <;> decide
  have outside : ¬ (inDom (copyDomain site) b.cpu.integer ∨ inDom (Stamp.stampDomain site) b.cpu.integer) := by
    intro active
    rcases active with h | h
    · exact beforeStamp (result.1 ▸ h.1)
    · exact afterStamp (result.1 ▸ h.1)
  have final := tail.final outside
  subst t
  exact result

theorem add_resolution {site : AddSite} {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = site.copyPC) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (temporary : site = .conv2d → Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom (copyDomain site) c.cpu.integer ∨ inDom (Stamp.stampDomain site) c.cpu.integer) s t) :
    t.cpu.integer.pc = site.finishedPC ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) := by
  obtain ⟨next, length, kept, _, _⟩ := add_resolution_exact image pc live link bound index count temporary previous run
  exact ⟨next, length, kept⟩

#print axioms add_resolution_exact

theorem add_conv_resolution {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (temporary : Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer ∨ inDom Stamp.domain c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x83788 ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) :=
  add_resolution (site := .conv2d) image pc live link bound index count (fun _ => temporary) previous run

#print axioms add_resolution
#print axioms add_conv_resolution

/-- A real FindOp miss, followed by count validation and the insertion's
copy and stamp, publishes the ConvEval callback in the live resolver. -/
theorem add_conv_from_temp {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop}
    {s entry ret checked insertion t : NoCompiler.Deployment.Linux.Config OS} {n : Nat}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x836ac) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (target : loadVal .ld s.cpu.integer.mem (loadVal .ld s.cpu.integer.mem
      (s.cpu.integer.reg 2 + 240)) = Lookup.entry)
    (alignedCount : aligned (s.cpu.integer.reg 2 + 528) 4)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (bound : n < 5)
    (temporary : Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (absent : ∀ k < n, loadVal .lw s.cpu.integer.mem
      (resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 k) + 40) ≠ 3)
    (call : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ConvLookupCaller.CallPC c.cpu.integer) s entry)
    (lookup : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom Lookup.domain c.cpu.integer) entry ret)
    (returned : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) ret checked)
    (guard : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => ConvInsertGuardPC c.cpu.integer) checked insertion)
    (insert : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom (copyDomain .conv2d) c.cpu.integer ∨
        inDom (Stamp.stampDomain .conv2d) c.cpu.integer) insertion t) :
    t.cpu.integer.pc = AddSite.finishedPC .conv2d ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) ∧
      loadVal .lw t.cpu.integer.mem (resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 n) + 40) =
        3 := by
  obtain ⟨entryPc, entryLive, entryLink, entrySP, entryMem, resolver, opcode⟩ :=
    ConvLookupCaller.call image pc live link target call
  have countAddress : s.cpu.integer.reg 2 + 240 + 288 = s.cpu.integer.reg 2 + 528 := by bv_omega
  have reflIndex : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have loadedCount : (loadVal .lwu entry.cpu.integer.mem (entry.cpu.integer.reg 10 + 288)).toNat = n := by
    rw [entryMem, resolver, countAddress, count, reflIndex]
  obtain ⟨checkPc, checkMem, _, checkSP, checkLive, checkLink, result⟩ :=
    Lookup.lookup_tag_process image entryPc entryLive (by rw [entryLink]; decide)
      (by rw [loadedCount]; omega) lookup returned
  have miss : checked.cpu.integer.reg 10 = 0 := by
    rcases result with noMatch | ⟨k, hk, ptr, tag⟩
    · exact noMatch.1
    · rw [loadedCount] at hk
      rw [entryMem, ptr, resolver, opcode] at tag
      exact (absent k hk tag).elim
  have checkSP' := checkSP.trans entrySP
  have checkMem' := checkMem.trans entryMem
  have checkCount : loadVal .lwu checked.cpu.integer.mem (checked.cpu.integer.reg 2 + 528) =
      BitVec.ofNat 64 n := by rw [checkSP', checkMem', count]
  obtain ⟨insertPC, insertLive, insertSP, insertLink, insertMem, index⟩ :=
    conv_insert_guard image (checkPc.trans entryLink) checkLive miss (by rwa [checkSP']) checkCount bound guard
  have insertSP' := insertSP.trans checkSP'
  have insertMem' := insertMem.trans checkMem'
  have stored : loadVal .lwu insertion.cpu.integer.mem (insertion.cpu.integer.reg 2 + 528) =
      BitVec.ofNat 64 n := by rw [insertSP', insertMem', count]
  have known : Registered insertion.cpu.integer.mem (insertion.cpu.integer.reg 2) :=
    insertMem'.symm ▸ (insertSP'.symm ▸ temporary)
  have old : Lookup.registeredConv
      (insertion.cpu.integer.setReg 10 (insertion.cpu.integer.reg 2 + 240)) := by
    apply Lookup.registeredConv_transport previous
    · rw [State.reg_setReg_same _ _ _ (by decide), State.reg_setReg_same _ _ _ (by decide), insertSP']
    · intro i _
      exact congrFun insertMem' _
    · intro k _ _ i _
      exact congrFun insertMem' _
    · intro k _ _ i _
      exact congrFun insertMem' _
  obtain ⟨finished, total, kept, exactTag, _⟩ := add_resolution_exact image insertPC insertLive
    (by rw [insertLink, checkLink, entryLink]; decide) bound index stored (fun _ => known) old insert
  have total' := congrArg (fun sp => (loadVal .lwu t.cpu.integer.mem (sp + 528)).toNat) insertSP'
  have kept' := congrArg (fun sp => Lookup.registeredConv (t.cpu.integer.setReg 10 (sp + 240))) insertSP'
  have tagAddress := congrArg (fun sp => loadVal .lw t.cpu.integer.mem
    (resolverSlot (sp + 240) (BitVec.ofNat 64 n) + 40)) insertSP'
  exact ⟨finished, total'.symm.trans total, kept' ▸ kept, tagAddress.symm.trans exactTag⟩

#print axioms add_conv_from_temp

end Person.Program.Dispatch.ResolverRegistration
