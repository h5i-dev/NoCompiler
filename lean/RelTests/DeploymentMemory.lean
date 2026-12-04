import RelTests.DeploymentFixtures
import RelTests.Sum
import RelTests.A64Basic

namespace NoCompiler.Deployment.Fixtures.Memory

private def leftBase : Word := 0x100078
private def rightBase : Word := 0x180078

private def rvSumL : Code := { RelTests.Sum.sumL with base := leftBase }
private def rvSumR : Code := { RelTests.Sum.sumR with base := rightBase }
private def armSumL : Code := ⟨leftBase, RelTests.A64Basic.code.words.extract 0 10⟩
private def armSumR : Code := ⟨rightBase, RelTests.A64Basic.code.words.extract 10 22⟩
private def rvCopyL : Code := ⟨leftBase, #[0x0005b603,0x00c53023,0x00008067]⟩
private def rvCopyR : Code := ⟨rightBase, #[0x0005b683,0x00d53023,0x00008067]⟩
private def armCopyL : Code := ⟨leftBase, #[0xf9400022,0xf9000002,0xd65f03c0]⟩
private def armCopyR : Code := ⟨rightBase, #[0xf9400023,0xf9000003,0xd65f03c0]⟩

private def body (c : Code) : Dom := [(c.base,4*c.words.size)]

private def rvSumCert : Rel.Cert :=
  { RelTests.Sum.cert with cuts := RelTests.Sum.cert.cuts.map fun cut =>
      { cut with pcL := leftBase + 8, pcR := rightBase + 12 } }

private def armSumCert : Rel.Cert :=
  { RelTests.A64Basic.X with cuts := RelTests.A64Basic.X.cuts.map fun cut =>
      { cut with pcL := leftBase + 12, pcR := rightBase + 12 } }

private def rvCopyCert : Rel.Cert := { outs := [Reg.a0], zone := 0 }
private def armCopyCert : Rel.Cert := { outs := [0], zone := 0 }

section
set_option maxRecDepth 32000

private def binds (page : PageRules) (machine : Nat) (bytes : ByteArray) (c : Code) : Bool :=
  match parseElfWith page machine bytes with
  | some elf => (elf.entry == c.base) && codeCheck elf c
  | none => false

example : binds LinuxRV64.pageRules 243 (deployment_elf "rv64-sum-left.elf") rvSumL = true ∧
    binds LinuxRV64.pageRules 243 (deployment_elf "rv64-sum-right.elf") rvSumR = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-sum-left.elf") armSumL = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-sum-right.elf") armSumR = true := by decide +kernel

example : binds LinuxRV64.pageRules 243 (deployment_elf "rv64-copy-left.elf") rvCopyL = true ∧
    binds LinuxRV64.pageRules 243 (deployment_elf "rv64-copy-right.elf") rvCopyR = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-copy-left.elf") armCopyL = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-copy-right.elf") armCopyR = true := by decide +kernel

end

theorem rvSumChecked :
    Rel.PartialEquiv rvSumL (body rvSumL) leftBase rvSumR (body rvSumR) rightBase
      rvSumCert.Pre rvSumCert.obs :=
  Rel.check_sound (by decide +kernel)

theorem armSumChecked :
    A64.Rel.PartialEquiv armSumL (body armSumL) leftBase armSumR (body armSumR) rightBase
      (A64.Rel.Pre armSumCert) (A64.Rel.obsOf armSumCert) :=
  A64.Rel.check_sound (by decide +kernel)

theorem rvCopyChecked :
    Rel.PartialEquiv rvCopyL (body rvCopyL) leftBase rvCopyR (body rvCopyR) rightBase
      rvCopyCert.Pre rvCopyCert.obs :=
  Rel.check_sound (by decide +kernel)

theorem armCopyChecked :
    A64.Rel.PartialEquiv armCopyL (body armCopyL) leftBase armCopyR (body armCopyR) rightBase
      (A64.Rel.Pre armCopyCert) (A64.Rel.obsOf armCopyCert) :=
  A64.Rel.check_sound (by decide +kernel)

example : Rel.check rvCopyL (body rvCopyL) leftBase
    { rvCopyR with words := rvCopyR.words.set! 1 0x00d53423 }
    (body rvCopyR) rightBase rvCopyCert = false := by decide +kernel

example : A64.Rel.check armCopyL (body armCopyL) leftBase
    { armCopyR with words := armCopyR.words.set! 1 0xf9000403 }
    (body armCopyR) rightBase armCopyCert = false := by decide +kernel

/-- The independent input windows represent the same logical sum array.
    This premise can be reused at every load offset of either implementation. -/
theorem sumArrayInputs {left right : Word → Byte} {baseL baseR : Word} {xs : List Word}
    (data : arr64 left baseL xs) (same : BytesAgree left right baseL baseR (8 * xs.length)) :
    arr64 right baseR xs := by
  intro i hi
  rw [← data i hi]
  exact congrArg (BitVec.ofNat 64) (same.readLE_at (offset := 8*i) (width := 8) (by omega)).symm

private def rvCopy (extra : Bool) : Code := if extra then rvCopyR else rvCopyL
private def temporary (extra : Bool) : Reg := if extra then 13 else 12

private theorem reachTo {c : Code} {P : Perm} {D : Dom} {s t : State} {i : Instr}
    (inside : D.mem s.pc) (live : s.exit = none) (fetch : c.instr s.pc = some i)
    (access : InstrOk P i s) (effect : exec i s = some t) :
    Reach c P D (· = t) s := by
  apply Reach.exec_step inside live fetch access
  rw [effect, Reach.opt_some]
  exact .done rfl

private theorem rvCopyExec (extra : Bool) (s : State) (P : Perm)
    (pc : s.pc = (rvCopy extra).base) (live : s.exit = none)
    (srcAligned : aligned (s.reg Reg.a1) 8) (dstAligned : aligned (s.reg Reg.a0) 8)
    (rd : P.canRead (s.reg Reg.a1) 8) (wr : P.canWrite (s.reg Reg.a0) 8)
    (linkAligned : aligned (s.reg Reg.ra) 4)
    (returns : ¬ (body (rvCopy extra)).mem (s.reg Reg.ra)) :
    Exec (rvCopy extra) P (body (rvCopy extra))
      (fun t => t.mem = writeLE s.mem (s.reg Reg.a0) (read64 s.mem (s.reg Reg.a1)).toNat 8) s := by
  let v := read64 s.mem (s.reg Reg.a1)
  let u := (s.setReg (temporary extra) v).setPc ((rvCopy extra).base + 4)
  let t := (u.setMem (writeLE s.mem (s.reg Reg.a0) v.toNat 8)).setPc ((rvCopy extra).base + 8)
  have uLive : u.exit = none := by cases extra <;> exact live
  have tLive : t.exit = none := uLive
  have dst : u.reg Reg.a0 = s.reg Reg.a0 := by
    cases extra <;> simp [u, temporary, State.reg, State.setReg, State.setPc, State.upd, Reg.a0]
  have value : u.reg (temporary extra) = v := by
    cases extra <;> simp [u, temporary, State.reg, State.setReg, State.setPc, State.upd]
  have link : t.reg Reg.ra = s.reg Reg.ra := by
    cases extra <;> simp [t, u, temporary, State.reg, State.setReg, State.setPc, State.setMem,
      State.upd, Reg.ra]
  have srcEA : ea s Reg.a1 0 = s.reg Reg.a1 := by simp [ea]
  have dstEA : ea u Reg.a0 0 = s.reg Reg.a0 := by simp [ea, dst]
  have loadFetch : (rvCopy extra).instr s.pc = some (.load .ld (temporary extra) Reg.a1 0) := by
    rw [pc]
    cases extra <;> decide
  have storeFetch : (rvCopy extra).instr u.pc = some (.store .sd Reg.a0 (temporary extra) 0) := by
    change (rvCopy extra).instr ((rvCopy extra).base + 4) = _
    cases extra <;> decide
  have retFetch : (rvCopy extra).instr t.pc = some (.jalr 0 Reg.ra 0) := by
    change (rvCopy extra).instr ((rvCopy extra).base + 8) = _
    cases extra <;> decide
  have d0 : (body (rvCopy extra)).mem s.pc := by rw [pc]; cases extra <;> decide
  have d1 : (body (rvCopy extra)).mem u.pc := by
    change (body (rvCopy extra)).mem ((rvCopy extra).base + 4)
    cases extra <;> decide
  have d2 : (body (rvCopy extra)).mem t.pc := by
    change (body (rvCopy extra)).mem ((rvCopy extra).base + 8)
    cases extra <;> decide
  have r0 : Reach (rvCopy extra) P (body (rvCopy extra)) (· = u) s := by
    apply reachTo d0 live loadFetch
    · change P.canRead (ea s Reg.a1 0) 8
      rwa [srcEA]
    · change aligned (s.reg Reg.a1) LdOp.ld.width at srcAligned
      simp only [exec]
      rw [srcEA, ite_eq_left srcAligned, pc]
      rfl
  have r1 : Reach (rvCopy extra) P (body (rvCopy extra)) (· = t) u := by
    apply reachTo d1 uLive storeFetch
    · change P.canWrite (ea u Reg.a0 0) 8
      rwa [dstEA]
    · change aligned (s.reg Reg.a0) StOp.sd.width at dstAligned
      simp only [exec]
      rw [dstEA, ite_eq_left dstAligned, value]
      have next : u.pc + 4 = (rvCopy extra).base + 8 := by
        change (rvCopy extra).base + 4 + 4 = _
        rw [BitVec.add_assoc]
        rfl
      rw [next]
      cases extra <;> rfl
  have r2 : Reach (rvCopy extra) P (body (rvCopy extra)) (· = t.setPc (s.reg Reg.ra)) t := by
    apply reachTo d2 tLive retFetch trivial
    simp only [exec, State.setReg, ↓reduceIte, jumpTo, link]
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
    rw [Rel.and_not_one_of_aligned linkAligned, ite_eq_left linkAligned]
  exact r0.trans fun _ h => h ▸ r1.trans fun _ h' => h' ▸
    r2.trans fun _ h'' => h'' ▸ .done ⟨.inl returns, rfl⟩

section
set_option maxRecDepth 32000

private def rvCopyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "rv64-copy-right.elf"
    else deployment_elf "rv64-copy-left.elf"
  (parseElf 243 bytes).getD (if extra then rvRight else rvLeft)

private theorem rvCopyBound (extra : Bool) : codeCheck (rvCopyElf extra) (rvCopy extra) = true := by
  cases extra <;> decide +kernel

private def rvCopyGrant (_ : Linux.Input) (s : State) : Perm :=
  ⟨[⟨s.reg Reg.a1,8⟩], [⟨s.reg Reg.a0,8⟩]⟩

private theorem rvCopyEffect (extra : Bool) (input : Linux.Input) (choice : LinuxRV64.Choice)
    (legal : (LinuxRV64.target testPolicy (rvCopyElf extra)).legal input choice) :
    let s := LinuxRV64.initial (rvCopyElf extra) input choice
    Linux.GrantFits (rvCopyElf extra) choice.toLayout (rvCopyGrant input s) →
    aligned (s.reg Reg.a1) 8 → aligned (s.reg Reg.a0) 8 →
    aligned (s.reg Reg.ra) 4 → ¬ (body (rvCopy extra)).mem (s.reg Reg.ra) →
    ∀ t, HwRun (body (rvCopy extra)) s t → Final (body (rvCopy extra)) t →
      t.mem = writeLE s.mem (s.reg Reg.a0) (read64 s.mem (s.reg Reg.a1)).toNat 8 := by
  intro s fits ha hb hra ret t run final
  have rd : (rvCopyGrant input s).canRead (s.reg Reg.a1) 8 :=
    Perm.canRead_of_covers (r := ⟨s.reg Reg.a1,8⟩) (by simp [rvCopyGrant]) (by simp [Region.covers])
  have wr : (rvCopyGrant input s).canWrite (s.reg Reg.a0) 8 :=
    Perm.canWrite_of_covers (r := ⟨s.reg Reg.a0,8⟩) (by simp [rvCopyGrant]) (by simp [Region.covers])
  have atEntry : s.pc = (rvCopy extra).base := by cases extra <;> rfl
  have checked := rvCopyExec extra s (rvCopyGrant input s) atEntry rfl ha hb rd wr hra ret
  have codeLoaded := codeCheck_loaded (rvCopyBound extra) (Linux.initialBacking input choice.toLayout)
  have execPage : ∀ x, (rvCopy extra).mem x → (LinuxRV64.pages (rvCopyElf extra) choice).exec x := by
    intro x hx
    have good := codeCheck_exec (rvCopyBound extra) hx
    simp only [Elf.execByte, Bool.and_eq_true] at good
    simp [LinuxRV64.pages, Linux.pageExec, good.1]
  exact checked.hw_final codeLoaded
    (RV64.Pages.protect execPage ⟨fun _ rd => fits.pageReadable rd, fun _ wr => fits.pageWritable wr⟩)
    run final

/-- Copy one word between independent source and destination addresses in two
real ELF images. Page and alignment hypotheses are local to each execution. -/
theorem rvCopyIndependent (inputL inputR : Linux.Input) (left right : LinuxRV64.Choice)
    (legalL : (LinuxRV64.target testPolicy (rvCopyElf false)).legal inputL left)
    (legalR : (LinuxRV64.target testPolicy (rvCopyElf true)).legal inputR right) :
    let sL := LinuxRV64.initial (rvCopyElf false) inputL left
    let sR := LinuxRV64.initial (rvCopyElf true) inputR right
    Linux.GrantFits (rvCopyElf false) left.toLayout (rvCopyGrant inputL sL) →
    Linux.GrantFits (rvCopyElf true) right.toLayout (rvCopyGrant inputR sR) →
    aligned (sL.reg Reg.a1) 8 → aligned (sL.reg Reg.a0) 8 →
    aligned (sR.reg Reg.a1) 8 → aligned (sR.reg Reg.a0) 8 →
    aligned (sL.reg Reg.ra) 4 → aligned (sR.reg Reg.ra) 4 →
    ¬ (body rvCopyL).mem (sL.reg Reg.ra) → ¬ (body rvCopyR).mem (sR.reg Reg.ra) →
    BytesAgree sL.mem sR.mem (sL.reg Reg.a1) (sR.reg Reg.a1) 8 →
    ∀ l r, HwRun (body rvCopyL) sL l → HwRun (body rvCopyR) sR r →
      Final (body rvCopyL) l → Final (body rvCopyR) r →
      read64 l.mem (sL.reg Reg.a0) = read64 r.mem (sR.reg Reg.a0) ∧
      (∀ x, ¬ (Region.mk (sL.reg Reg.a0) 8).mem x → l.mem x = sL.mem x) ∧
      (∀ x, ¬ (Region.mk (sR.reg Reg.a0) 8).mem x → r.mem x = sR.mem x) := by
  intro sL sR fitsL fitsR rdL wrL rdR wrR linkL linkR retL retR same l r runL runR finalL finalR
  rw [rvCopyEffect false inputL left legalL fitsL rdL wrL linkL retL l runL finalL,
      rvCopyEffect true inputR right legalR fitsR rdR wrR linkR retR r runR finalR]
  exact same.copy64

end

end NoCompiler.Deployment.Fixtures.Memory
