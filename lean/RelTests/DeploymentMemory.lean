import RelTests.DeploymentFixtures
import NoCompiler.Deployment.Certificate
import RelTests.Sum
import RelTests.SumTotal
import RelTests.A64Basic
import NoCompiler.A64.Sound.Store
import NoCompiler.A64.Sound.Call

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

private def rvMemcpyL : Code := ⟨leftBase,
  #[0x00050693,0x00060e63,0x0005c703,0x00e68023,0x00158593,0x00168693,0xfff60613,0xfe0616e3,0x00008067]⟩
private def rvMemcpyR : Code := ⟨rightBase, rvMemcpyL.words.set! 2 0x0005c783 |>.set! 3 0x00f68023⟩
private def armMemcpyL : Code := ⟨leftBase,
  #[0xaa0003e3,0xb40000e2,0x39400024,0x39000064,0x91000421,0x91000463,0xf1000442,0x54ffff61,0xd65f03c0]⟩
private def armMemcpyR : Code := ⟨rightBase, armMemcpyL.words.set! 2 0x39400025 |>.set! 3 0x39000065⟩

private def memcpyCert (out count src dst link : Reg) (preserved : List Reg) : Rel.Cert :=
  let regs : List (Reg × Rel.Tm) :=
    [(out, .var out.val), (count, .var 32), (src, .var 33), (dst, .var 34), (link, .var link.val)] ++
      preserved.map (fun r => (r, .var r.val))
  { outs := [out], zone := 0, cuts :=
    [{ pcL := leftBase + 8, pcR := rightBase + 8, vars := [32,33,34],
       regsL := regs, regsR := regs }] }

private def rvMemcpyCert : Rel.Cert := memcpyCert 10 12 11 13 1 []
private def armMemcpyCert : Rel.Cert := memcpyCert 0 2 1 3 30 A64.preservedRegs

theorem rvMemcpyChecked :
    Rel.PartialEquiv rvMemcpyL (body rvMemcpyL) leftBase rvMemcpyR (body rvMemcpyR) rightBase
      rvMemcpyCert.Pre rvMemcpyCert.obs :=
  Rel.check_sound (by decide +kernel)

theorem armMemcpyChecked :
    A64.Rel.PartialEquiv armMemcpyL (body armMemcpyL) leftBase armMemcpyR (body armMemcpyR) rightBase
      (A64.Rel.Pre armMemcpyCert) (A64.Rel.obsOf armMemcpyCert) :=
  A64.Rel.check_sound (by decide +kernel)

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

example : binds LinuxRV64.pageRules 243 (deployment_elf "rv64-memcpy-left.elf") rvMemcpyL = true ∧
    binds LinuxRV64.pageRules 243 (deployment_elf "rv64-memcpy-right.elf") rvMemcpyR = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-memcpy-left.elf") armMemcpyL = true ∧
    binds LinuxA64.pageRules 183 (deployment_elf "aarch64-memcpy-right.elf") armMemcpyR = true := by
  decide +kernel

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

private def sumWords (mem : Word → Byte) (src acc : Word) : Nat → Word
  | 0 => acc
  | n+1 => sumWords mem (src+8) (acc + read64 mem src) n

private theorem sumWords_agree {m m' : Word → Byte} {p p' a : Word} {n : Nat}
    (same : BytesAgree m m' p p' (8*n)) : sumWords m p a n = sumWords m' p' a n := by
  induction n generalizing p p' a with
  | zero => rfl
  | succ n ih =>
    have word : read64 m p = read64 m' p' := by
      have read := same.readLE_at (offset := 0) (width := 8) (by omega)
      simpa only [read64, BitVec.add_zero] using congrArg (BitVec.ofNat 64) read
    simp only [sumWords, word]
    apply ih
    intro i hi
    have h := same (8+i) (by omega)
    change m (p + 8#64 + BitVec.ofNat 64 i) = m' (p' + 8#64 + BitVec.ofNat 64 i)
    simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using h

private def sumAccess (P : Perm) (p : Word) (n : Nat) : Prop :=
  ∀ i < n, aligned (p + BitVec.ofNat 64 (8*i)) 8 ∧
    P.canRead (p + BitVec.ofNat 64 (8*i)) 8

private theorem sumAccess_tail {P : Perm} {p : Word} {n : Nat}
    (access : sumAccess P p (n+1)) : sumAccess P (p+8) n := by
  intro i hi
  have h := access (i+1) (by omega)
  rw [show 8 * (i+1) = 8 + 8*i by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at h
  exact h

private def sumNext (s : State) : State :=
  let s' := s.setReg 13 (read64 s.mem (s.reg 10))
  let s' := s'.setReg 12 (s.reg 12 + read64 s.mem (s.reg 10))
  let s' := (s'.setReg 11 (s.reg 11 - 1)).setReg 10 (s.reg 10 + 8)
  s'.setPc (leftBase+24)

private theorem sumIteration (s : State) (P : Perm)
    (pc : s.pc = leftBase + 8) (live : s.exit = none)
    (rd : P.canRead (s.reg 10) 8) (ha : aligned (s.reg 10) 8) :
    Reach rvSumL P (body rvSumL) (· = sumNext s) s := by
  let v := read64 s.mem (s.reg 10)
  let u := (s.setReg 13 v).setPc (leftBase+12)
  let t := (u.setReg 12 (s.reg 12+v)).setPc (leftBase+16)
  let d := (t.setReg 11 (s.reg 11-1)).setPc (leftBase+20)
  have ld : Reach rvSumL P (body rvSumL) (· = u) s := by
    apply reachTo (show (body rvSumL).mem s.pc by rw [pc]; decide) live
      (show rvSumL.instr s.pc = some (.load .ld 13 10 0) by rw [pc]; decide)
    · change P.canRead (ea s 10 0) 8
      simpa [ea] using rd
    · have e : ea s 10 0 = s.reg 10 := by simp [ea]
      change aligned (s.reg 10) LdOp.ld.width at ha
      simp only [exec]
      rw [e, ite_eq_left ha, pc, BitVec.add_assoc]
      rfl
  have add : Reach rvSumL P (body rvSumL) (· = t) u := by
    apply reachTo (s := u) (show (body rvSumL).mem (leftBase+12) by decide) live
      (show rvSumL.instr (leftBase+12) = some (.rop .add 12 13 12) by decide) trivial
    have a : u.reg 13 = v := by simp [u, State.setReg, State.setPc, State.reg, State.upd]
    have b : u.reg 12 = s.reg 12 := by simp [u, State.setReg, State.setPc, State.reg, State.upd]
    simp only [exec, evalR, a,b]
    rw [BitVec.add_comm v]
    rfl
  have sub : Reach rvSumL P (body rvSumL) (· = d) t := by
    apply reachTo (s := t) (show (body rvSumL).mem (leftBase+16) by decide) live
      (show rvSumL.instr (leftBase+16) = some (.iop .addi 11 11 (-1)) by decide) trivial
    have a : t.reg 11 = s.reg 11 := by simp [t,u,State.setReg, State.setPc, State.reg, State.upd]
    simp only [exec,evalI,a]
    rw [show (-1 : BitVec 12).signExtend 64 = -1#64 by decide, ← BitVec.sub_eq_add_neg]
    rfl
  have advance : Reach rvSumL P (body rvSumL) (· = sumNext s) d := by
    apply reachTo (s := d) (show (body rvSumL).mem (leftBase+20) by decide) live
      (show rvSumL.instr (leftBase+20) = some (.iop .addi 10 10 8) by decide) trivial
    have a : d.reg 10 = s.reg 10 := by simp [d,t,u,State.setReg, State.setPc, State.reg, State.upd]
    simp only [exec,evalI,a]
    rfl
  exact ld.trans fun _ h => h ▸ add.trans fun _ h' => h' ▸ sub.trans fun _ h'' => h'' ▸ advance

private theorem sumFinish (P : Perm) (s : State)
    (pc : s.pc = leftBase+28) (live : s.exit = none)
    (link : aligned (s.reg Reg.ra) 4) (outside : ¬ (body rvSumL).mem (s.reg Reg.ra)) :
    Exec rvSumL P (body rvSumL) (fun t => t.reg 10 = s.reg 12) s := by
  let u := (s.setReg 10 (s.reg 12)).setPc (leftBase+32)
  have move : Reach rvSumL P (body rvSumL) (· = u) s := by
    apply reachTo (show (body rvSumL).mem s.pc by rw [pc]; decide) live
      (show rvSumL.instr s.pc = some (.iop .addi 10 12 0) by rw [pc]; decide) trivial
    simp [exec,evalI,pc,u] <;> rfl
  have ra : u.reg Reg.ra = s.reg Reg.ra := by
    simp [u, Reg.ra, State.setReg, State.setPc, State.reg, State.upd]
  have ret : Reach rvSumL P (body rvSumL) (· = u.setPc (s.reg Reg.ra)) u := by
    apply reachTo (s := u) (show (body rvSumL).mem (leftBase+32) by decide) live
      (show rvSumL.instr (leftBase+32) = some (.jalr 0 Reg.ra 0) by decide) trivial
    simp only [exec, State.setReg, ↓reduceIte, jumpTo, ra]
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero,
      Rel.and_not_one_of_aligned link, ite_eq_left link]
  exact move.trans fun _ h => h ▸ ret.trans fun _ e => e ▸ .done ⟨.inl outside, by
    simp [u, State.setReg, State.setPc, State.reg, State.upd]⟩

private theorem sumLoop (P : Perm) (n : Nat) (s : State)
    (bound : n < 2^64) (count : s.reg 11 = BitVec.ofNat 64 n)
    (pc : s.pc = leftBase + if n = 0 then 28 else 8)
    (live : s.exit = none) (link : aligned (s.reg Reg.ra) 4)
    (outside : ¬ (body rvSumL).mem (s.reg Reg.ra)) (access : sumAccess P (s.reg 10) n) :
    Exec rvSumL P (body rvSumL) (fun t => t.reg 10 = sumWords s.mem (s.reg 10) (s.reg 12) n) s := by
  induction n generalizing s with
  | zero => exact sumFinish P s pc live link outside
  | succ n ih =>
    let u := sumNext s
    let t := u.setPc (leftBase + if n = 0 then 28 else 8)
    obtain ⟨ha, rd⟩ := access 0 (by omega)
    change aligned (s.reg 10 + 0#64) 8 at ha
    change P.canRead (s.reg 10 + 0#64) 8 at rd
    rw [BitVec.add_zero] at ha rd
    have step := sumIteration s P (by simpa using pc) live rd ha
    have count' : u.reg 11 = BitVec.ofNat 64 n := by
      have h : u.reg 11 = s.reg 11 - 1 := by
        simp [u,sumNext,State.setPc,State.setReg,State.reg,State.upd]
      rw [h,count,BitVec.ofNat_add]
      bv_omega
    have source : t.reg 10 = s.reg 10 + 8 := by
      simp [t,u,sumNext,State.setPc,State.setReg,State.reg,State.upd]
    have total : t.reg 12 = s.reg 12 + read64 s.mem (s.reg 10) := by
      simp [t,u,sumNext,State.setPc,State.setReg,State.reg,State.upd]
    have ret : t.reg Reg.ra = s.reg Reg.ra := by
      simp [t,u,sumNext,Reg.ra,State.setPc,State.setReg,State.reg,State.upd]
    have branch : Reach rvSumL P (body rvSumL) (· = t) u := by
      apply reachTo (s := u) (show (body rvSumL).mem (leftBase+24) by decide) live
        (show rvSumL.instr (leftBase+24) = some (.branch .bne 11 0 (-16)) by decide) trivial
      have zero : u.reg 0 = 0#64 := by simp [State.reg]
      have nz : n ≠ 0 → BitVec.ofNat 64 n ≠ 0#64 := by
        intro hn h
        apply hn
        have v := congrArg BitVec.toNat h
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega), BitVec.toNat_zero] using v
      simp only [exec,evalBr,count',zero]
      by_cases hn : n = 0
      · simp [hn,t,u,sumNext] <;> rfl
      · have h := nz hn
        simp [h,hn,jumpTo,t,u,sumNext,State.setPc,leftBase,aligned]
    have tail := ih t (by omega) count' rfl live (ret.symm ▸ link) (ret.symm ▸ outside)
      (by rw [source]; exact sumAccess_tail access)
    have eq : sumWords t.mem (t.reg 10) (t.reg 12) n =
        sumWords s.mem (s.reg 10) (s.reg 12) (n+1) := by
      rw [source,total]
      rfl
    exact step.trans fun _ e => e ▸ branch.trans fun _ e' => e' ▸ (show Exec _ _ _ _ t from eq ▸ tail)


private theorem rvSumExec (s : State) (P : Perm)
    (pc : s.pc = leftBase) (live : s.exit = none)
    (link : aligned (s.reg Reg.ra) 4) (outside : ¬ (body rvSumL).mem (s.reg Reg.ra))
    (access : sumAccess P (s.reg 10) (s.reg 11).toNat) :
    Exec rvSumL P (body rvSumL) (fun t => t.reg 10 = sumWords s.mem (s.reg 10) 0 (s.reg 11).toNat) s := by
  let n := (s.reg 11).toNat
  let u := (s.setReg 12 0).setPc (leftBase+4)
  let t := u.setPc (leftBase + if n = 0 then 28 else 8)
  have init : Reach rvSumL P (body rvSumL) (· = u) s := by
    apply reachTo (show (body rvSumL).mem s.pc by rw [pc]; decide) live
      (show rvSumL.instr s.pc = some (.iop .addi 12 0 0) by rw [pc]; decide) trivial
    have zero : s.reg 0 = 0#64 := by simp [State.reg]
    simp [exec,evalI,pc,zero,u]
  have test : Reach rvSumL P (body rvSumL) (· = t) u := by
    apply reachTo (s := u) (show (body rvSumL).mem (leftBase+4) by decide) live
      (show rvSumL.instr (leftBase+4) = some (.branch .beq 11 0 24) by decide) trivial
    have zero : u.reg 0 = 0#64 := by simp [State.reg]
    have count : u.reg 11 = s.reg 11 := by simp [u,State.setPc,State.setReg,State.reg,State.upd]
    have isZero : s.reg 11 = 0#64 ↔ n = 0 := by
      change s.reg 11 = 0#64 ↔ (s.reg 11).toNat = 0
      constructor
      · intro h
        rw [h]
        rfl
      · intro h
        exact BitVec.eq_of_toNat_eq h
    simp only [exec,evalBr,count,zero]
    by_cases hn : n = 0
    · rw [isZero.mpr hn]
      simp [hn,jumpTo,u,t,State.setPc,aligned,leftBase]
    · have nz : s.reg 11 ≠ 0#64 := fun h => hn (isZero.mp h)
      simp [nz,hn,u,t,State.setPc,leftBase]
  have src : t.reg 10 = s.reg 10 := by simp [t,u,State.setPc,State.setReg,State.reg,State.upd]
  have ra : t.reg Reg.ra = s.reg Reg.ra := by
    simp [t,u,Reg.ra,State.setPc,State.setReg,State.reg,State.upd]
  have acc : t.reg 12 = 0 := by simp [t,u,State.setPc,State.setReg,State.reg,State.upd]
  have cnt : t.reg 11 = BitVec.ofNat 64 n := by
    rw [show t.reg 11 = s.reg 11 by simp [t,u,State.setPc,State.setReg,State.reg,State.upd]]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have run := sumLoop P n t (s.reg 11).isLt cnt rfl live (ra.symm ▸ link) (ra.symm ▸ outside)
    (by rwa [src])
  have h : sumWords t.mem (t.reg 10) (t.reg 12) n = sumWords s.mem (s.reg 10) 0 n := by
    rw [src,acc]
    rfl
  exact init.trans fun _ e => e ▸ test.trans fun _ e' => e' ▸
    (show Exec _ _ _ _ t from h ▸ run)


section
set_option maxRecDepth 32000

private def rvSumElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "rv64-sum-right.elf"
    else deployment_elf "rv64-sum-left.elf"
  (parseElf 243 bytes).getD (if extra then rvRight else rvLeft)

private theorem rvSumBound (extra : Bool) :
    codeCheck (rvSumElf extra) (if extra then rvSumR else rvSumL) = true := by
  cases extra <;> decide +kernel

private theorem sumRightValue {s t : State} (pc : s.pc = rightBase) (entry : Rel.RelEntry
    (body rvSumL) (body rvSumR) s) (count : (s.reg 11).toNat ≤ 2^61)
    (access : sumAccess Perm.top (s.reg 10) (s.reg 11).toNat)
    (right : Rel.Run rvSumR (body rvSumR) s t) :
    t.reg 10 = sumWords s.mem (s.reg 10) 0 (s.reg 11).toNat := by
  let common := s.setPc leftBase
  have safe := rvSumExec common Perm.top rfl entry.live entry.retAligned entry.retL access
  obtain ⟨l, run, value⟩ := Rel.Exec.run_exists safe
  have pre : rvSumCert.Pre common := by
    intro f member
    have h := List.mem_singleton.mp member
    subst f
    change (!(BitVec.ofNat 64 (2^61)).ult (s.reg 11)) = true
    simpa [BitVec.ult, BitVec.toNat_ofNat] using count
  have start : common.setPc rightBase = s := by cases s; simp_all [common,State.setPc]
  have obs := rvSumChecked common l t rfl ⟨entry.live, entry.retL, entry.retR, entry.retAligned⟩ pre run (start.symm ▸ right)
  exact (obs.2.2.2.1 10 (by decide)).symm.trans value

/-- Read the same logical array at unrelated addresses. Run the certified
left implementation at the right layout in the relational semantics to
recover the result of the optimized implementation. -/
theorem rvSumIndependent (inputL inputR : Linux.Input) (left right : LinuxRV64.Choice)
    (_legalL : (LinuxRV64.target testPolicy (rvSumElf false)).legal inputL left)
    (_legalR : (LinuxRV64.target testPolicy (rvSumElf true)).legal inputR right) :
    let sL := LinuxRV64.initial (rvSumElf false) inputL left
    let sR := LinuxRV64.initial (rvSumElf true) inputR right
    rvSumL.Loaded sL.mem ∧ rvSumR.Loaded sR.mem ∧
    (let n := (sL.reg 11).toNat
     (sR.reg 11).toNat = n → n ≤ 2^61 →
     sumAccess Perm.top (sL.reg 10) n → sumAccess Perm.top (sR.reg 10) n →
     aligned (sL.reg Reg.ra) 4 → ¬ (body rvSumL).mem (sL.reg Reg.ra) →
     Rel.RelEntry (body rvSumL) (body rvSumR) sR →
     BytesAgree sL.mem sR.mem (sL.reg 10) (sR.reg 10) (8*n) →
     ∀ l r, Rel.Run rvSumL (body rvSumL) sL l → Rel.Run rvSumR (body rvSumR) sR r →
       l.reg 10 = r.reg 10) := by
  intro sL sR
  refine ⟨codeCheck_loaded (rvSumBound false) (Linux.initialBacking inputL left.toLayout),
    codeCheck_loaded (rvSumBound true) (Linux.initialBacking inputR right.toLayout), ?_⟩
  intro n sameN bound accessL accessR linkL retL entryR data l r runL runR
  have safe := rvSumExec sL Perm.top rfl rfl linkL retL accessL
  have lEq := Rel.Exec.run_all safe l runL
  have rEq := sumRightValue rfl entryR (by rw [sameN]; exact bound) (by rwa [sameN]) runR
  rw [lEq, rEq, sameN]
  exact sumWords_agree data

private def rvSumRightTyped : Typed.Fn :=
  { RelTests.SumTotal.Right.fn_sum_endptr with entry := rightBase }

private theorem rvSumRightSafe (T : Typed.TokEnv) :
    Typed.Meets rvSumR (body rvSumR) rightBase T rvSumRightTyped.sig :=
  Typed.Fn.check_sound_leaf rvSumRightTyped rvSumR T (by decide +kernel) rfl

/-- Apply the sum certificate to independently loaded hardware executions.
The read and protection contracts belong to each side's own layout. -/
theorem rvSumIndependentHardware (inputL inputR : Linux.Input) (left right : LinuxRV64.Choice)
    (legalL : (LinuxRV64.target testPolicy (rvSumElf false)).legal inputL left)
    (legalR : (LinuxRV64.target testPolicy (rvSumElf true)).legal inputR right)
    (P : Perm) (T : Typed.TokEnv) (args : Typed.Val × Typed.TokFp) :
    let sL := LinuxRV64.initial (rvSumElf false) inputL left
    let sR := LinuxRV64.initial (rvSumElf true) inputR right
    let n := (sL.reg 11).toNat
    (sR.reg 11).toNat = n → n ≤ 2^61 →
    sumAccess P (sL.reg 10) n → sumAccess Perm.top (sR.reg 10) n →
    Linux.GrantFits (rvSumElf false) left.toLayout P →
    Linux.GrantFits (rvSumElf true) right.toLayout ((rvSumRightTyped.sig.spec T).perm args sR) →
    aligned (sL.reg Reg.ra) 4 → ¬ (body rvSumL).mem (sL.reg Reg.ra) →
    ¬ (body rvSumL).mem (sR.reg Reg.ra) →
    Entry (body rvSumR) rightBase sR → rvSumRightTyped.sig.Pre T args.1 args.2 sR →
    BytesAgree sL.mem sR.mem (sL.reg 10) (sR.reg 10) (8*n) →
    ∀ l r, HwRun (body rvSumL) sL l → HwRun (body rvSumR) sR r →
      Final (body rvSumL) l → Final (body rvSumR) r →
      l.reg 10 = r.reg 10 := by
  intro sL sR n sameN bound readL readR fitsL fitsR alignedL retL retR entryR preR data l r runL runR endL endR
  obtain ⟨loadedL,loadedR,equiv⟩ := rvSumIndependent inputL inputR left right legalL legalR
  have execL := rvSumExec sL P rfl rfl alignedL retL readL
  have execR := rvSumRightSafe T args sR entryR preR
  have protects {elf : Elf} {layout : Linux.Layout} {c : Code} {P : Perm}
      (bound : codeCheck elf c = true) (fits : Linux.GrantFits elf layout P) : Protected c P := by
    intro x wr inCode
    have good := codeCheck_exec bound inCode
    simp only [Elf.execByte, Bool.and_eq_true] at good
    have page := fits.pageWritable wr
    simp [Linux.pageWrite, Linux.pageExec, good.1] at page
  have relL := rvRunOfHardware execL loadedL (protects (rvSumBound false) fitsL) runL endL
  have relR := rvRunOfHardware execR loadedR (protects (rvSumBound true) fitsR) runR endR
  have accessL : sumAccess Perm.top (sL.reg 10) n := by
    intro i hi
    obtain ⟨ha, rd⟩ := readL i hi
    exact ⟨ha, Perm.canRead_mono (Rel.Perm.le_top P) rd⟩
  exact equiv sameN bound accessL readR alignedL retL
    ⟨entryR.live,retR,entryR.ret,entryR.retAligned⟩ data l r relL relR


end


private def rvMemcpy (extra : Bool) : Code := if extra then rvMemcpyR else rvMemcpyL
private def byteTmp (extra : Bool) : Reg := if extra then 15 else 14

private def memcpyNext (extra : Bool) (s : State) : State :=
  let src := s.reg 11
  let dst := s.reg 13
  let s := s.setReg (byteTmp extra) (read8 s.mem src)
  let s := (s.setMem (copyByteStep s.mem src dst)).setReg 11 (src + 1)
  let s := (s.setReg 13 (dst + 1)).setReg 12 (s.reg 12 - 1)
  s.setPc ((rvMemcpy extra).base + 28)

private theorem read8_byte (m : Word → Byte) (a : Word) :
    BitVec.ofNat 8 (read8 m a).toNat = m a := by
  have h := (m a).isLt
  simp only [read8, readLE, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxHeartbeats 1000000 in
private theorem memcpyIteration (extra : Bool) (P : Perm) (s : State)
    (pc : s.pc = (rvMemcpy extra).base + 8) (live : s.exit = none)
    (rd : P.canRead (s.reg 11) 1) (wr : P.canWrite (s.reg 13) 1) :
    Reach (rvMemcpy extra) P (body (rvMemcpy extra)) (· = memcpyNext extra s) s := by
  let c := rvMemcpy extra
  let src := s.reg 11
  let dst := s.reg 13
  let v := read8 s.mem src
  let u := (s.setReg (byteTmp extra) v).setPc (c.base + 12)
  let t := (u.setMem (copyByteStep s.mem src dst)).setPc (c.base + 16)
  let a := (t.setReg 11 (src+1)).setPc (c.base + 20)
  let b := (a.setReg 13 (dst+1)).setPc (c.base + 24)
  have sameDst : u.reg 13 = dst := by
    cases extra <;> simp [u, dst, byteTmp, State.setReg, State.setPc, State.reg, State.upd]
  have sameSrc : t.reg 11 = src := by
    cases extra <;> simp [t, u, src, byteTmp, State.setReg, State.setMem, State.setPc, State.reg, State.upd]
  have prevDst : a.reg 13 = dst := by
    cases extra <;> simp [a,t,u,dst,byteTmp,State.setReg,State.setMem,State.setPc,State.reg,State.upd]
  have tmp : u.reg (byteTmp extra) = v := by
    cases extra <;> simp [u, byteTmp, State.setReg, State.setPc, State.reg, State.upd]
  have ld : Reach c P (body c) (· = u) s := by
    apply reachTo (show (body c).mem s.pc by rw [pc]; cases extra <;> decide) live
      (show c.instr s.pc = some (.load .lbu (byteTmp extra) 11 0) by rw [pc]; cases extra <;> decide)
    · simpa [InstrOk, ea, LdOp.width] using rd
    · simp only [exec]
      have ea0 : ea s 11 0 = src := by simp [ea, src]
      rw [ea0, pc]
      simp [aligned, LdOp.width, loadVal, u, v, c, BitVec.add_assoc, Nat.mod_one]
  have st : Reach c P (body c) (· = t) u := by
    apply reachTo (s := u) (show (body c).mem (c.base+12) by cases extra <;> decide) (by cases extra <;> exact live)
      (show c.instr (c.base+12) = some (.store .sb 13 (byteTmp extra) 0) by cases extra <;> decide)
    · simpa [InstrOk, ea, sameDst, StOp.width, dst] using wr
    · simp only [exec]
      have ea0 : ea u 13 0 = dst := by simp [ea, sameDst]
      rw [ea0, tmp]
      have narrow : (read8 s.mem src).setWidth 8 = s.mem src := by
        rw [← BitVec.ofNat_toNat]
        exact read8_byte _ _
      cases extra <;> simp [aligned, StOp.width, writeLE, t, u, v, State.setReg,
        State.setPc, State.setMem, byteTmp, narrow, BitVec.add_assoc, Nat.mod_one] <;> rfl
  have incSrc : Reach c P (body c) (· = a) t := by
    apply reachTo (s := t) (show (body c).mem (c.base+16) by cases extra <;> decide) (by cases extra <;> exact live)
      (show c.instr (c.base+16) = some (.iop .addi 11 11 1) by cases extra <;> decide) trivial
    simp only [exec, evalI, sameSrc]
    change some ((t.setReg 11 (src+1)).setPc (c.base+16+4)) = _
    rw [BitVec.add_assoc]
    rfl
  have incDst : Reach c P (body c) (· = b) a := by
    apply reachTo (s := a) (show (body c).mem (c.base+20) by cases extra <;> decide) (by cases extra <;> exact live)
      (show c.instr (c.base+20) = some (.iop .addi 13 13 1) by cases extra <;> decide) trivial
    simp only [exec, evalI, prevDst]
    change some ((a.setReg 13 (dst+1)).setPc (c.base+20+4)) = _
    rw [BitVec.add_assoc]
    rfl
  have decCount : Reach c P (body c) (· = memcpyNext extra s) b := by
    apply reachTo (s := b) (show (body c).mem (c.base+24) by cases extra <;> decide) (by cases extra <;> exact live)
      (show c.instr (c.base+24) = some (.iop .addi 12 12 (-1)) by cases extra <;> decide) trivial
    have count : b.reg 12 = s.reg 12 := by
      cases extra <;> simp [b,a,t,u,byteTmp,State.setPc,State.setReg,State.setMem,State.reg,State.upd]
    simp only [exec, evalI, count]
    rw [show (-1 : BitVec 12).signExtend 64 = -1#64 by decide, ← BitVec.sub_eq_add_neg]
    change some ((b.setReg 12 (s.reg 12 - 1)).setPc (c.base+24+4)) = _
    rw [BitVec.add_assoc]
    cases extra <;> rfl
  exact ld.trans fun _ h => h ▸ st.trans fun _ h' => h' ▸ incSrc.trans fun _ h'' => h'' ▸
    incDst.trans fun _ h''' => h''' ▸ decCount


private def memcpyAccess (P : Perm) (src dst : Word) (n : Nat) : Prop :=
  ∀ i < n, P.canRead (src + BitVec.ofNat 64 i) 1 ∧ P.canWrite (dst + BitVec.ofNat 64 i) 1

private theorem memcpyAccess_tail {P : Perm} {src dst : Word} {n : Nat}
    (ok : memcpyAccess P src dst (n+1)) : memcpyAccess P (src+1) (dst+1) n := by
  intro i hi
  have h := ok (i+1) (by omega)
  simp only [Nat.add_comm i, BitVec.ofNat_add, ← BitVec.add_assoc] at h
  exact h

private theorem memcpyNext_registers (extra : Bool) (s : State) :
    (memcpyNext extra s).reg 11 = s.reg 11 + 1 ∧
    (memcpyNext extra s).reg 13 = s.reg 13 + 1 ∧
    (memcpyNext extra s).reg 12 = s.reg 12 - 1 ∧
    (memcpyNext extra s).reg Reg.ra = s.reg Reg.ra := by
  cases extra <;> simp [memcpyNext, byteTmp, Reg.ra, State.setReg, State.setMem, State.setPc,
    State.reg, State.upd]

private theorem memcpyBranch (extra : Bool) (P : Perm) (s : State) (n : Nat)
    (bound : n < 2^64) (pc : s.pc = (rvMemcpy extra).base + 28)
    (live : s.exit = none) (count : s.reg 12 = BitVec.ofNat 64 n) :
    Reach (rvMemcpy extra) P (body (rvMemcpy extra))
      (· = s.setPc ((rvMemcpy extra).base + if n = 0 then 32 else 8)) s := by
  apply reachTo (show (body (rvMemcpy extra)).mem s.pc by rw [pc]; cases extra <;> decide) live
    (show (rvMemcpy extra).instr s.pc = some (.branch .bne 12 0 (-20)) by
      rw [pc]; cases extra <;> decide) trivial
  have zero : s.reg 0 = 0 := by simp [State.reg]
  have hzero : (BitVec.ofNat 64 n : Word) = 0 ↔ n = 0 := by
    constructor
    · intro h
      have hh := congrArg BitVec.toNat h
      change (BitVec.ofNat 64 n).toNat = (0#64).toNat at hh
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, BitVec.toNat_zero] using hh
    · rintro rfl
      rfl
  by_cases hn : n = 0
  · simp [exec, evalBr, count, zero, hn, pc, BitVec.add_assoc]
  · have nz : (BitVec.ofNat 64 n : Word) ≠ 0#64 := fun h => hn (hzero.mp h)
    have target : (rvMemcpy extra).base + 28#64 + 18446744073709551596#64 =
        (rvMemcpy extra).base + 8 := by cases extra <;> decide
    have alignedTarget : aligned ((rvMemcpy extra).base + 8#64) 4 := by cases extra <;> decide
    simp [exec, evalBr, count, zero, hn, nz, pc, target, jumpTo, alignedTarget]

private theorem memcpyFinish (extra : Bool) (P : Perm) (s : State)
    (pc : s.pc = (rvMemcpy extra).base + 32) (live : s.exit = none)
    (link : aligned (s.reg Reg.ra) 4) (ret : ¬ (body (rvMemcpy extra)).mem (s.reg Reg.ra)) :
    Exec (rvMemcpy extra) P (body (rvMemcpy extra)) (fun t => t.mem = s.mem) s := by
  have run : Reach (rvMemcpy extra) P (body (rvMemcpy extra)) (· = s.setPc (s.reg Reg.ra)) s := by
    apply reachTo (show (body (rvMemcpy extra)).mem s.pc by rw [pc]; cases extra <;> decide) live
      (show (rvMemcpy extra).instr s.pc = some (.jalr 0 Reg.ra 0) by rw [pc]; cases extra <;> decide)
      trivial
    simp only [exec, State.setReg, ↓reduceIte, jumpTo]
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero,
      Rel.and_not_one_of_aligned link, ite_eq_left link]
  exact run.trans fun _ h => h ▸ .done ⟨.inl ret,rfl⟩

private theorem memcpyLoop (extra : Bool) (P : Perm) (n : Nat) (s : State)
    (bound : n < 2^64) (count : s.reg 12 = BitVec.ofNat 64 n)
    (pc : s.pc = (rvMemcpy extra).base + if n = 0 then 32 else 8)
    (live : s.exit = none) (link : aligned (s.reg Reg.ra) 4)
    (ret : ¬ (body (rvMemcpy extra)).mem (s.reg Reg.ra))
    (access : memcpyAccess P (s.reg 11) (s.reg 13) n) :
    Exec (rvMemcpy extra) P (body (rvMemcpy extra))
      (fun t => t.mem = copyForward s.mem (s.reg 11) (s.reg 13) n) s := by
  induction n generalizing s with
  | zero => exact memcpyFinish extra P s pc live link ret
  | succ n ih =>
    have p : s.pc = (rvMemcpy extra).base + 8 := by simpa using pc
    obtain ⟨rd, wr⟩ := access 0 (by omega)
    simp only [BitVec.add_zero] at rd wr
    let t := memcpyNext extra s
    obtain ⟨src, dst, cnt, ra⟩ := memcpyNext_registers extra s
    have cnt' : t.reg 12 = BitVec.ofNat 64 n := by
      rw [show t.reg 12 = _ from cnt, count, BitVec.ofNat_add]
      bv_omega
    have live' : t.exit = none := by cases extra <;> exact live
    let u := t.setPc ((rvMemcpy extra).base + if n = 0 then 32 else 8)
    have loop := ih u (by omega) cnt' rfl live' (ra.symm ▸ link) (ra.symm ▸ ret)
      (by change memcpyAccess P (t.reg 11) (t.reg 13) n; rw [src, dst]; exact memcpyAccess_tail access)
    have eq : copyForward u.mem (u.reg 11) (u.reg 13) n =
        copyForward s.mem (s.reg 11) (s.reg 13) (n+1) := by
      change copyForward t.mem (t.reg 11) (t.reg 13) n = _
      rw [src, dst]
      cases extra <;> rfl
    exact (memcpyIteration extra P s p live rd wr).trans fun _ h => h ▸
      (memcpyBranch extra P t n (by omega) rfl live' cnt').trans fun _ e => e ▸
        (show Exec _ _ _ _ u from eq ▸ loop)


private theorem rvMemcpyExec (extra : Bool) (P : Perm) (s : State)
    (pc : s.pc = (rvMemcpy extra).base) (live : s.exit = none)
    (link : aligned (s.reg Reg.ra) 4) (ret : ¬ (body (rvMemcpy extra)).mem (s.reg Reg.ra))
    (access : memcpyAccess P (s.reg 11) (s.reg 10) (s.reg 12).toNat) :
    Exec (rvMemcpy extra) P (body (rvMemcpy extra))
      (fun t => t.mem = copyForward s.mem (s.reg 11) (s.reg 10) (s.reg 12).toNat) s := by
  let n := (s.reg 12).toNat
  let u := (s.setReg 13 (s.reg 10)).setPc ((rvMemcpy extra).base+4)
  let t := u.setPc ((rvMemcpy extra).base + if n = 0 then 32 else 8)
  have setDst : Reach (rvMemcpy extra) P (body (rvMemcpy extra)) (· = u) s := by
    apply reachTo (show (body (rvMemcpy extra)).mem s.pc by rw [pc]; cases extra <;> decide) live
      (show (rvMemcpy extra).instr s.pc = some (.iop .addi 13 10 0) by rw [pc]; cases extra <;> decide)
      trivial
    simp [exec, evalI, pc, u]
  have guard : Reach (rvMemcpy extra) P (body (rvMemcpy extra)) (· = t) u := by
    apply reachTo (s := u) (show (body (rvMemcpy extra)).mem ((rvMemcpy extra).base+4) by cases extra <;> decide)
      live (show (rvMemcpy extra).instr ((rvMemcpy extra).base+4) = some (.branch .beq 12 0 28) by cases extra <;> decide)
      trivial
    have cnt : u.reg 12 = s.reg 12 := by simp [u, State.setPc, State.setReg, State.reg, State.upd]
    have z : u.reg 0 = 0#64 := by simp [State.reg]
    have isZero : s.reg 12 = 0#64 ↔ n = 0 := by
      change s.reg 12 = 0#64 ↔ (s.reg 12).toNat = 0
      constructor
      · intro h
        rw [h]
        rfl
      · intro h
        exact BitVec.eq_of_toNat_eq h
    have target : (rvMemcpy extra).base + 4#64 + 28#64 = (rvMemcpy extra).base + 32#64 := by cases extra <;> decide
    have hal : aligned ((rvMemcpy extra).base + 32#64) 4 := by cases extra <;> decide
    simp only [exec, evalBr, cnt, z]
    by_cases hn : n = 0
    · have h := isZero.mpr hn
      rw [h]
      simp [hn, jumpTo, target, hal, u, t, State.setPc]
    · have h : s.reg 12 ≠ 0#64 := fun e => hn (isZero.mp e)
      simp [h, hn, u, t, State.setPc, BitVec.add_assoc]
  have sameSrc : t.reg 11 = s.reg 11 := by simp [t,u,State.setPc,State.setReg,State.reg,State.upd]
  have sameDst : t.reg 13 = s.reg 10 := by simp [t,u,State.setPc,State.setReg,State.reg,State.upd]
  have sameLink : t.reg Reg.ra = s.reg Reg.ra := by
    simp [t,u,State.setPc,State.setReg,State.reg,State.upd,Reg.ra]
  have sameCount : t.reg 12 = BitVec.ofNat 64 n := by
    rw [show t.reg 12 = s.reg 12 by simp [t,u,State.setPc,State.setReg,State.reg,State.upd]]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have run := memcpyLoop extra P n t (s.reg 12).isLt sameCount rfl live
    (sameLink.symm ▸ link) (sameLink.symm ▸ ret) (by rwa [sameSrc, sameDst])
  have eq : copyForward t.mem (t.reg 11) (t.reg 13) n =
      copyForward s.mem (s.reg 11) (s.reg 10) n := by rw [sameSrc,sameDst]; rfl
  exact setDst.trans fun _ h => h ▸ guard.trans fun _ h' => h' ▸
    (show Exec _ _ _ _ t from eq ▸ run)


section
set_option maxRecDepth 32000

private def rvMemcpyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "rv64-memcpy-right.elf"
    else deployment_elf "rv64-memcpy-left.elf"
  (parseElf 243 bytes).getD (if extra then rvRight else rvLeft)

private theorem rvMemcpyBound (extra : Bool) :
    codeCheck (rvMemcpyElf extra) (rvMemcpy extra) = true := by cases extra <;> decide +kernel

private def memcpyGrant (s : State) : Perm :=
  let n := (s.reg 12).toNat
  ⟨[⟨s.reg 11,n⟩], [⟨s.reg 10,n⟩]⟩

private theorem memcpyGrant_access (s : State) :
    memcpyAccess (memcpyGrant s) (s.reg 11) (s.reg 10) (s.reg 12).toNat := by
  intro i hi
  have within (a : Word) : (Region.mk a (s.reg 12).toNat).covers (a + BitVec.ofNat 64 i) 1 := by
    unfold Region.covers
    change (a + BitVec.ofNat 64 i - a).toNat + 1 ≤ (s.reg 12).toNat
    rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (s.reg 12).isLt; omega)]
    omega
  exact ⟨Perm.canRead_of_covers (r := ⟨s.reg 11,(s.reg 12).toNat⟩)
      (by simp [memcpyGrant]) (within _),
    Perm.canWrite_of_covers (r := ⟨s.reg 10,(s.reg 12).toNat⟩)
      (by simp [memcpyGrant]) (within _)⟩

private theorem rvMemcpyHardware (extra : Bool) (input : Linux.Input) (choice : LinuxRV64.Choice)
    (_legal : (LinuxRV64.target testPolicy (rvMemcpyElf extra)).legal input choice) :
    let s := LinuxRV64.initial (rvMemcpyElf extra) input choice
    Linux.GrantFits (rvMemcpyElf extra) choice.toLayout (memcpyGrant s) →
    aligned (s.reg Reg.ra) 4 → ¬ (body (rvMemcpy extra)).mem (s.reg Reg.ra) →
    ∀ t, HwRun (body (rvMemcpy extra)) s t → Final (body (rvMemcpy extra)) t →
      Rel.Run (rvMemcpy extra) (body (rvMemcpy extra)) s t ∧
      t.mem = copyForward s.mem (s.reg 11) (s.reg 10) (s.reg 12).toNat := by
  intro s fits link ret t run final
  have atEntry : s.pc = (rvMemcpy extra).base := by cases extra <;> rfl
  have safe := rvMemcpyExec extra (memcpyGrant s) s atEntry rfl link ret (memcpyGrant_access s)
  have loaded := codeCheck_loaded (rvMemcpyBound extra) (Linux.initialBacking input choice.toLayout)
  have codeProtected : Protected (rvMemcpy extra) (memcpyGrant s) := by
    intro x wr inCode
    have good := codeCheck_exec (rvMemcpyBound extra) inCode
    simp only [Elf.execByte, Bool.and_eq_true] at good
    have page := fits.pageWritable wr
    simp [Linux.pageWrite, Linux.pageExec, good.1] at page
  exact ⟨rvRunOfHardware safe loaded codeProtected run final,
    safe.hw_final loaded codeProtected run final⟩

/-- Apply the ordinary certificate at the right execution's layout. The
left implementation can run at that layout in the checker semantics without
changing the deployed right state. Its checked copy effect then specifies the
right execution through the certificate's full-memory observation. -/
private theorem rvMemcpyRightEffect {s r : State}
    (pc : s.pc = rightBase) (live : s.exit = none)
    (linkAligned : aligned (s.reg Reg.ra) 4)
    (retL : ¬ (body rvMemcpyL).mem (s.reg Reg.ra))
    (retR : ¬ (body rvMemcpyR).mem (s.reg Reg.ra))
    (right : Rel.Run rvMemcpyR (body rvMemcpyR) s r) :
    r.mem = copyForward s.mem (s.reg 11) (s.reg 10) (s.reg 12).toNat := by
  let s₀ := s.setPc leftBase
  have execL := rvMemcpyExec false (memcpyGrant s₀) s₀ rfl live linkAligned retL
    (memcpyGrant_access s₀)
  obtain ⟨l, runL, effectL⟩ := Rel.Exec.run_exists execL
  have relEntry : Rel.RelEntry (body rvMemcpyL) (body rvMemcpyR) s₀ :=
    ⟨live, retL, retR, linkAligned⟩
  have pre : rvMemcpyCert.Pre s₀ := by simp [Rel.Cert.Pre, rvMemcpyCert, memcpyCert]
  have entryR : s₀.setPc rightBase = s := by cases s; simp_all [s₀, State.setPc]
  have obs := rvMemcpyChecked s₀ l r rfl relEntry pre runL (entryR.symm ▸ right)
  have same : l.mem = r.mem := by
    funext x
    apply obs.2.2.2.2
    simp [Rel.Cert.obs, rvMemcpyCert, memcpyCert, Spec.stackRegion, Region.mem]
  exact same.symm.trans effectL

/-- The linked RV64 memcpy loops work for independent sources and
destinations, including length zero. Each side must grant its own windows
and the source must be disjoint from the destination on that side. -/
theorem rvMemcpyIndependent (inputL inputR : Linux.Input) (left right : LinuxRV64.Choice)
    (legalL : (LinuxRV64.target testPolicy (rvMemcpyElf false)).legal inputL left)
    (legalR : (LinuxRV64.target testPolicy (rvMemcpyElf true)).legal inputR right) :
    let sL := LinuxRV64.initial (rvMemcpyElf false) inputL left
    let sR := LinuxRV64.initial (rvMemcpyElf true) inputR right
    let n := (sL.reg 12).toNat
    (sR.reg 12).toNat = n →
    Linux.GrantFits (rvMemcpyElf false) left.toLayout (memcpyGrant sL) →
    Linux.GrantFits (rvMemcpyElf true) right.toLayout (memcpyGrant sR) →
    aligned (sL.reg Reg.ra) 4 → aligned (sR.reg Reg.ra) 4 →
    ¬ (body rvMemcpyL).mem (sL.reg Reg.ra) → ¬ (body rvMemcpyR).mem (sR.reg Reg.ra) →
    ¬ (body rvMemcpyL).mem (sR.reg Reg.ra) →
    (∀ i < n, ∀ j < n,
      sL.reg 11 + BitVec.ofNat 64 i ≠ sL.reg 10 + BitVec.ofNat 64 j) →
    (∀ i < n, ∀ j < n,
      sR.reg 11 + BitVec.ofNat 64 i ≠ sR.reg 10 + BitVec.ofNat 64 j) →
    BytesAgree sL.mem sR.mem (sL.reg 11) (sR.reg 11) n →
    ∀ l r, HwRun (body rvMemcpyL) sL l → HwRun (body rvMemcpyR) sR r →
      Final (body rvMemcpyL) l → Final (body rvMemcpyR) r →
      BytesAgree l.mem r.mem (sL.reg 10) (sR.reg 10) n ∧
      (∀ x, ¬ (Region.mk (sL.reg 10) n).mem x → l.mem x = sL.mem x) ∧
      (∀ x, ¬ (Region.mk (sR.reg 10) n).mem x → r.mem x = sR.mem x) := by
  intro sL sR n sameN fitsL fitsR linkL linkR retL retR retReplay sepL sepR same l r runL runR endL endR
  obtain ⟨_, effectL⟩ := rvMemcpyHardware false inputL left legalL fitsL linkL retL l runL endL
  have runR' := (rvMemcpyHardware true inputR right legalR fitsR linkR retR r runR endR).1
  have effectR := rvMemcpyRightEffect rfl rfl linkR retReplay retR runR'
  change l.mem = copyForward sL.mem (sL.reg 11) (sL.reg 10) n at effectL
  change r.mem = copyForward sR.mem (sR.reg 11) (sR.reg 10) (sR.reg 12).toNat at effectR
  rw [sameN] at effectR
  have bound : n ≤ 2^64 := Nat.le_of_lt (sL.reg 12).isLt
  rw [effectL, effectR, copyForward_eq_copyBytes _ _ _ bound sepL,
    copyForward_eq_copyBytes _ _ _ bound sepR]
  exact ⟨same.copyBytes bound, fun _ => copyBytes_outside, fun _ => copyBytes_outside⟩

end


section
open Arm64 NoCompiler.A64
set_option maxRecDepth 32000

private def armCopy (extra : Bool) : Code := if extra then armCopyR else armCopyL
private def armTmp (extra : Bool) : Arm64.Reg := .gpr (if extra then 3 else 2)
private def armSrc : AddrMode := .Offset (.gpr 1) 0
private def armDst : AddrMode := .Offset (.gpr 0) 0

private theorem armAdvance {c : Code} {D : Dom} {P : NoCompiler.Perm}
    {s t : Arm64.State} {i : Arm64.Instr}
    (inside : InD D s) (fetch : instrAt c s.pc = some i) (allowed : A64.InstrOk P i s)
    (effect : A64.exec i s = t) (live : t.status = .Running) :
    A64.Reach c P D (· = t) s := by
  rw [← effect] at live ⊢
  exact Core.Reach.one inside ⟨_,.exec inside.2 fetch allowed live⟩
    (fun _ h => step_det fetch allowed h)

private theorem armCopyExec (extra : Bool) (s : Arm64.State) (P : NoCompiler.Perm)
    (pc : s.pc = (armCopy extra).base) (live : s.status = .Running)
    (rd : P.canRead (xr s 1) 8) (wr : P.canWrite (xr s 0) 8)
    (mr : s.mem.canRead (xr s 1) 8 = true) (mw : s.mem.canWrite (xr s 0) 8 = true)
    (returns : ¬ (body (armCopy extra)).mem (xr s 30)) :
    A64.Exec (armCopy extra) P (body (armCopy extra))
      (fun t => A64.Rel.view t.mem =
        writeLE (A64.Rel.view s.mem) (xr s 0) (s.mem.read64 (xr s 1)).toNat 8) s := by
  let v := s.mem.read64 (xr s 1)
  let u := (s.writeReg64 (armTmp extra) v).advancePC
  let t := (u.setMem (s.mem.write64 (xr s 0) v)).advancePC
  have src : evalAddrMode s armSrc = (xr s 1,none) := by
    simp [armSrc, evalAddrMode, Arm64.State.readReg64, xr]
  have dst : evalAddrMode u armDst = (xr s 0,none) := by
    cases extra <;> simp [u, armDst, armTmp, evalAddrMode, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.advancePC, xr, RegFile.read, RegFile.write]
  have value : u.readReg64 (armTmp extra) = v := by
    cases extra <;> simp [u, armTmp, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, RegFile.read, RegFile.write]
  have link : t.readReg64 (.gpr 30) = xr s 30 := by
    cases extra <;> simp [t, u, armTmp, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setMem, xr, RegFile.read, RegFile.write]
  have uPC : u.pc = (armCopy extra).base + 4 := congrArg (· + 4) pc
  have tPC : t.pc = (armCopy extra).base + 8 := by
    change u.pc + 4 = _
    rw [uPC, BitVec.add_assoc]
    rfl
  have lFetch : instrAt (armCopy extra) s.pc = some (.ldr .W64 .X64 false (armTmp extra) armSrc) := by
    rw [pc]
    cases extra <;> decide
  have sFetch : instrAt (armCopy extra) u.pc = some (.str .X64 (armTmp extra) armDst) := by
    rw [uPC]
    cases extra <;> decide
  have rFetch : instrAt (armCopy extra) t.pc = some (.ret (.gpr 30)) := by
    rw [tPC]
    cases extra <;> decide
  have d0 : (body (armCopy extra)).mem s.pc := by rw [pc]; cases extra <;> decide
  have d1 : (body (armCopy extra)).mem u.pc := by rw [uPC]; cases extra <;> decide
  have d2 : (body (armCopy extra)).mem t.pc := by rw [tPC]; cases extra <;> decide
  have r0 : A64.Reach (armCopy extra) P (body (armCopy extra)) (· = u) s := by
    apply armAdvance ⟨d0,live⟩ lFetch
    · change P.canRead (evalAddrMode s armSrc).1 8
      rwa [src]
    · rw [exec_ldr]
      simp only [execLdr, src]
      have h : checkAddrSPAligned s armSrc = true := rfl
      simp [h, mr, u, v, Arm64.State.writeReg, Memory.readSized]
    · exact live
  have r1 : A64.Reach (armCopy extra) P (body (armCopy extra)) (· = t) u := by
    apply armAdvance ⟨d1,live⟩ sFetch
    · change P.canWrite (evalAddrMode u armDst).1 8
      rwa [dst]
    · have ok : u.mem.canWrite (evalAddrMode u armDst).1 (MemWidth.X64.bytes) = true := by
        rw [dst]
        exact mw
      rw [exec_str_eq (by rfl) ok, dst, value]
      rfl
    · exact live
  have r2 : A64.Reach (armCopy extra) P (body (armCopy extra)) (· = t.setPC (xr s 30)) t :=
    armAdvance ⟨d2,live⟩ rFetch trivial (by rw [exec_ret, link]) live
  exact r0.trans fun _ e => e ▸ r1.trans fun _ e' => e' ▸ r2.trans fun _ e'' => e'' ▸
    .done ⟨fun inside => returns inside.1, A64.Rel.view_writeSized s.mem .X64 _ _⟩

private def armCopyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "aarch64-copy-right.elf"
    else deployment_elf "aarch64-copy-left.elf"
  (parseElfWith LinuxA64.pageRules 183 bytes).getD (if extra then armRight else armLeft)

private theorem armCopyBound (extra : Bool) : codeCheck (armCopyElf extra) (armCopy extra) = true := by
  cases extra <;> decide +kernel

private def armCopyEntry (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (src dst link : Word) : Arm64.State :=
  let s := LinuxA64.initial (armCopyElf extra) input choice
  let s := s.writeReg64 (.gpr 1) src
  let s := s.writeReg64 (.gpr 0) dst
  s.writeReg64 (.gpr 30) link

private def armCopyGrant (src dst : Word) : NoCompiler.Perm := ⟨[⟨src,8⟩], [⟨dst,8⟩]⟩

private theorem armCopyEffect (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (_legal : (LinuxA64.target testPolicy (armCopyElf extra)).legal input choice)
    (src dst link : Word) {svc : Arm64.State → Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc) :
    let s := armCopyEntry extra input choice src dst link
    Linux.GrantFits (armCopyElf extra) choice.toLayout (armCopyGrant src dst) →
    ¬ (body (armCopy extra)).mem link →
    ∀ t, A64.HwRun svc (body (armCopy extra)) s t → ¬ InD (body (armCopy extra)) t →
      A64.Rel.view t.mem =
        writeLE (A64.Rel.view s.mem) dst (read64 (A64.Rel.view s.mem) src).toNat 8 := by
  intro s fits ret t run final
  let P := armCopyGrant src dst
  have rd : P.canRead src 8 :=
    Perm.canRead_of_covers (r := ⟨src,8⟩) (by simp [P, armCopyGrant]) (by simp [Region.covers])
  have wr : P.canWrite dst 8 :=
    Perm.canWrite_of_covers (r := ⟨dst,8⟩) (by simp [P, armCopyGrant]) (by simp [Region.covers])
  have mapped : Mapped P s.mem :=
    LinuxA64.mapped (fun _ h => fits.pageReadable h) (fun _ h => fits.pageWritable h)
  have mr : s.mem.canRead src 8 = true :=
    canRead_of_bytes _ _ _ (fun i hi => mapped.1 _ (rd i hi))
  have mw : s.mem.canWrite dst 8 = true :=
    canWrite_of_bytes _ _ _ (fun i hi => mapped.2 _ (wr i hi))
  have atEntry : s.pc = (armCopy extra).base := by cases extra <;> rfl
  have hs : xr s 1 = src := rfl
  have hd : xr s 0 = dst := rfl
  have hl : xr s 30 = link := rfl
  have checked := armCopyExec extra s P atEntry rfl (hs ▸ rd) (hd ▸ wr)
      (hs ▸ mr) (hd ▸ mw) (hl ▸ ret)
  have codeProtected : Protected (armCopy extra) P := by
    intro x written inCode
    have good := codeCheck_exec (armCopyBound extra) inCode
    simp only [Elf.execByte, Bool.and_eq_true] at good
    have page := fits.pageWritable written
    simp [Linux.pageWrite, Linux.pageExec, good.1] at page
  have result := A64.Exec.hw_final handler checked
    (LinuxA64.loaded (armCopyBound extra) input choice.toLayout) codeProtected run final
  have inputWord : read64 (A64.Rel.view s.mem) src = s.mem.read64 src := by
    unfold read64
    rw [A64.Rel.readLE_view8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simpa only [hs, hd, inputWord] using result

/-- Each AArch64 image uses its own mappings and addresses. If source bytes
match, all finished hardware runs write the same destination word and
preserve memory outside their respective destination windows. -/
theorem armCopyIndependent (inputL inputR : Linux.Input) (left right : LinuxA64.Choice)
    (legalL : (LinuxA64.target testPolicy (armCopyElf false)).legal inputL left)
    (legalR : (LinuxA64.target testPolicy (armCopyElf true)).legal inputR right)
    (srcL srcR dstL dstR linkL linkR : Word) {svc : Arm64.State → Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc) :
    let sL := armCopyEntry false inputL left srcL dstL linkL
    let sR := armCopyEntry true inputR right srcR dstR linkR
    Linux.GrantFits (armCopyElf false) left.toLayout (armCopyGrant srcL dstL) →
    Linux.GrantFits (armCopyElf true) right.toLayout (armCopyGrant srcR dstR) →
    ¬ (body armCopyL).mem linkL → ¬ (body armCopyR).mem linkR →
    BytesAgree (A64.Rel.view sL.mem) (A64.Rel.view sR.mem) srcL srcR 8 →
    ∀ l r, A64.HwRun svc (body armCopyL) sL l → A64.HwRun svc (body armCopyR) sR r →
      ¬ InD (body armCopyL) l → ¬ InD (body armCopyR) r →
      read64 (A64.Rel.view l.mem) dstL = read64 (A64.Rel.view r.mem) dstR ∧
      (∀ x, ¬ (Region.mk dstL 8).mem x → l.mem.read8 x = sL.mem.read8 x) ∧
      (∀ x, ¬ (Region.mk dstR 8).mem x → r.mem.read8 x = sR.mem.read8 x) := by
  intro sL sR fitsL fitsR retL retR same l r runL runR stopL stopR
  change read64 (A64.Rel.view l.mem) dstL = read64 (A64.Rel.view r.mem) dstR ∧
    (∀ x, ¬ (Region.mk dstL 8).mem x → A64.Rel.view l.mem x = A64.Rel.view sL.mem x) ∧
    (∀ x, ¬ (Region.mk dstR 8).mem x → A64.Rel.view r.mem x = A64.Rel.view sR.mem x)
  rw [armCopyEffect false inputL left legalL srcL dstL linkL handler fitsL retL l runL stopL,
    armCopyEffect true inputR right legalR srcR dstR linkR handler fitsR retR r runR stopR]
  exact same.copy64


end

end NoCompiler.Deployment.Fixtures.Memory
