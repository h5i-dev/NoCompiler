import RelTests.DeploymentFixtures
import NoCompiler.Deployment.Certificate
import RelTests.Sum
import RelTests.SumTotal
import RelTests.A64Basic
import TypedTests.A64Sum
import NoCompiler.A64.Sound.Store
import NoCompiler.A64.Sound.Call

namespace NoCompiler.Deployment.Fixtures.Memory

private def leftBase : Word := 0x100078
private def rightBase : Word := 0x180078

private def rvSumL : Code := { RelTests.Sum.sumL with base := leftBase }
private def rvSumR : Code := { RelTests.Sum.sumR with base := rightBase }
private def armSumL : Code := ⟨leftBase, #[0xb4000101,0x91000008,0xd2800000,0xf8408509,0xd1000421,0x8b000120,0xb5ffffa1,0xd65f03c0,0xd2800000,0xd65f03c0]⟩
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
  #[0x91000003,0xb40000e2,0x39400024,0x39000064,0x91000421,0x91000463,0xd1000442,0xb5ffff62,0xd65f03c0]⟩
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

example : Rel.check rvMemcpyL (body rvMemcpyL) leftBase
    { rvMemcpyR with words := rvMemcpyR.words.set! 3 0x00f680a3 }
    (body rvMemcpyR) rightBase rvMemcpyCert = false := by decide +kernel

example : A64.Rel.check armMemcpyL (body armMemcpyL) leftBase
    { armMemcpyR with words := armMemcpyR.words.set! 3 0x39000465 }
    (body armMemcpyR) rightBase armMemcpyCert = false := by decide +kernel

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

private theorem memcpyRegionAccess (src dst : Word) (n : Nat) (bound : n < 2^64) :
    memcpyAccess ⟨[⟨src,n⟩], [⟨dst,n⟩]⟩ src dst n := by
  intro i hi
  have within (a : Word) : (Region.mk a n).covers (a + BitVec.ofNat 64 i) 1 := by
    unfold Region.covers
    change (a + BitVec.ofNat 64 i - a).toNat + 1 ≤ n
    rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨Perm.canRead_of_covers (r := ⟨src,n⟩) (by simp) (within _),
    Perm.canWrite_of_covers (r := ⟨dst,n⟩) (by simp) (within _)⟩

private theorem memcpyGrant_access (s : State) :
    memcpyAccess (memcpyGrant s) (s.reg 11) (s.reg 10) (s.reg 12).toNat :=
  memcpyRegionAccess _ _ _ (s.reg 12).isLt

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

private def memcpySig (dst src count : Reg) : Typed.Sig :=
  { params := [0,1,2], inRegs := [(dst,.var 0),(src,.var 1),(count,.var 2)],
    borrow := [
      ⟨⟨.tt,.bytes ⟨.var 0,.var 2,.rw,false,[]⟩⟩,[]⟩,
      ⟨⟨.tt,.bytes ⟨.var 1,.var 2,.ro,false,[]⟩⟩,[]⟩],
    outRegs := [(dst,.var 0)] }

private def rvMemcpyRightTyped : Typed.Fn :=
  let sig := memcpySig 10 11 12
  let regVar := Typed.keptRegs.zipIdx.map fun (r, i) => (r, 10+i)
  let kept := regVar.map fun (r,v) => (r, Typed.IExpr.var v)
  let caps : List Typed.HCap := sig.borrow.zipIdx.map fun (b,i) => ⟨i,b.cap,some i⟩
  let done : Typed.STy := { regs := kept ++ [(10,.var 0)], caps := caps, facts := [] }
  let entry := { done with regs := done.regs ++ [(11,.var 1),(12,.var 2)] }
  let start := { entry with regs := (13,.var 0) :: entry.regs }
  let k : Typed.IExpr := .var 3
  let offset := (Typed.IExpr.var 2).sub k
  let src := (Typed.IExpr.var 1).add offset
  let dst := (Typed.IExpr.var 0).add offset
  let loop (sp dp n : Typed.IExpr) : Typed.STy :=
    { done with
      regs := done.regs ++ [(11,sp),(12,n),(13,dp)]
      facts := [.le (.lit 1) k,.le k (.var 2)] }
  let nextSrc := src.add (.lit 1)
  let nextDst := dst.add (.lit 1)
  { sig := sig, entry := rightBase, size := 9, regVar := regVar, fresh := 32,
    loops := [{ head := 2,last := 7,vars := [3],meas := k }],
    types := [(0,entry),(1,start),(2,loop src dst k),(3,loop src dst k),(4,loop src dst k),
      (5,loop nextSrc dst k),(6,loop nextSrc nextDst k),(7,loop nextSrc nextDst (k.sub (.lit 1))),(8,done)] }

private theorem rvMemcpyRightSafe (T : Typed.TokEnv) :
    Typed.Meets rvMemcpyR (body rvMemcpyR) rightBase T rvMemcpyRightTyped.sig :=
  Typed.Fn.check_sound_leaf rvMemcpyRightTyped rvMemcpyR T (by decide +kernel) rfl

/-- The linked RV64 memcpy loops work for independent sources and
destinations, including length zero. Each side must grant its own windows
and the source must be disjoint from the destination on that side. -/
theorem rvMemcpyIndependent (inputL inputR : Linux.Input) (left right : LinuxRV64.Choice)
    (legalL : (LinuxRV64.target testPolicy (rvMemcpyElf false)).legal inputL left)
    (_legalR : (LinuxRV64.target testPolicy (rvMemcpyElf true)).legal inputR right)
    (T : Typed.TokEnv) (args : Typed.Val × Typed.TokFp) :
    let sL := LinuxRV64.initial (rvMemcpyElf false) inputL left
    let sR := LinuxRV64.initial (rvMemcpyElf true) inputR right
    let n := (sL.reg 12).toNat
    (sR.reg 12).toNat = n →
    Linux.GrantFits (rvMemcpyElf false) left.toLayout (memcpyGrant sL) →
    Linux.GrantFits (rvMemcpyElf true) right.toLayout ((rvMemcpyRightTyped.sig.spec T).perm args sR) →
    Entry (body rvMemcpyR) rightBase sR → rvMemcpyRightTyped.sig.Pre T args.1 args.2 sR →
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
  intro sL sR n sameN fitsL fitsR entryR preR linkL linkR retL retR retReplay sepL sepR same l r runL runR endL endR
  obtain ⟨_, effectL⟩ := rvMemcpyHardware false inputL left legalL fitsL linkL retL l runL endL
  have safeR := rvMemcpyRightSafe T args sR entryR preR
  have protectedR : Protected rvMemcpyR ((rvMemcpyRightTyped.sig.spec T).perm args sR) := by
    intro x wr inCode
    have good := codeCheck_exec (rvMemcpyBound true) inCode
    simp only [Elf.execByte, Bool.and_eq_true] at good
    have page := fitsR.pageWritable wr
    simp [Linux.pageWrite, Linux.pageExec, good.1] at page
  have runR' := rvRunOfHardware safeR
    (codeCheck_loaded (rvMemcpyBound true) (Linux.initialBacking inputR right.toLayout)) protectedR runR endR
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


private def armMemcpy (extra : Bool) : Code := if extra then armMemcpyR else armMemcpyL
private def armByteTmp (extra : Bool) : Arm64.Reg := .gpr (if extra then 5 else 4)
private def armByteDst : AddrMode := .Offset (.gpr 3) 0

private def armInc (rd rn : Arm64.Reg) (n : BitVec 12) : Arm64.Instr :=
  .addSubImm .W64 .ADD rd rn n false

private def armDec : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false

private theorem armIncExec (s : Arm64.State) (rd rn : Arm64.Reg) (n : BitVec 12) :
    A64.exec (armInc rd rn n) s =
      (s.writeReg64 rd (s.readReg64 rn + n.zeroExtend 64)).advancePC := by
  change (s.writeReg64 rd (AddWithCarry64 (s.readReg64 rn) (n.zeroExtend 64) false).1).advancePC = _
  rw [awc_add]

private theorem armDecExec (s : Arm64.State) :
    A64.exec armDec s = (s.writeReg64 (.gpr 2) (xr s 2 - 1)).advancePC := by
  change (s.writeReg64 (.gpr 2) (AddWithCarry64 (xr s 2) (~~~1#64) true).1).advancePC = _
  rw [A64.Rel.awc64_sub]
  rfl

private def armMemcpyNext (extra : Bool) (s : Arm64.State) : Arm64.State :=
  let a := xr s 1
  let b := xr s 3
  let value := (s.mem.read8 a).zeroExtend 64
  let t := s.writeReg64 (armByteTmp extra) value
  let t := (t.setMem (s.mem.writeSized .B8 b value)).writeReg64 (.gpr 1) (a+1)
  let t := (t.writeReg64 (.gpr 3) (b+1)).writeReg64 (.gpr 2) (xr s 2-1)
  t.setPC ((armMemcpy extra).base+28)

private theorem armMemcpyIteration (extra : Bool) (P : NoCompiler.Perm) (s : Arm64.State)
    (pc : s.pc = (armMemcpy extra).base+8) (live : s.status = .Running)
    (mapped : Mapped P s.mem) (rd : P.canRead (xr s 1) 1) (wr : P.canWrite (xr s 3) 1) :
    A64.Reach (armMemcpy extra) P (body (armMemcpy extra)) (· = armMemcpyNext extra s) s := by
  let c := armMemcpy extra
  let a := xr s 1
  let b := xr s 3
  let v := (s.mem.read8 a).zeroExtend 64
  let u := (s.writeReg64 (armByteTmp extra) v).setPC (c.base+12)
  let t := (u.setMem (s.mem.writeSized .B8 b v)).setPC (c.base+16)
  let f := (t.writeReg64 (.gpr 1) (a+1)).setPC (c.base+20)
  let g := (f.writeReg64 (.gpr 3) (b+1)).setPC (c.base+24)
  have addressSrc : evalAddrMode s armSrc = (a,none) := by
    simp [armSrc,a,evalAddrMode,Arm64.State.readReg64,xr]
  have addressDst : evalAddrMode u armByteDst = (b,none) := by
    cases extra <;> simp [u,b,armByteDst,armByteTmp,evalAddrMode,Arm64.State.readReg64,
      Arm64.State.writeReg64,Arm64.State.setPC,xr,RegFile.read,RegFile.write]
  have got : u.readReg64 (armByteTmp extra) = v := by
    cases extra <;> simp [u,armByteTmp,Arm64.State.readReg64,Arm64.State.writeReg64,
      Arm64.State.setPC,RegFile.read,RegFile.write]
  have read : s.mem.canRead a 1 = true := by
    apply mapped.1
    simpa only [BitVec.add_zero] using rd 0 (by decide)
  have write : u.mem.canWrite b 1 = true := by
    apply mapped.2
    simpa only [BitVec.add_zero] using wr 0 (by decide)
  have src : t.readReg64 (.gpr 1) = a := by
    cases extra <;> simp [t,u,a,armByteTmp,Arm64.State.readReg64,Arm64.State.writeReg64,
      Arm64.State.setMem,Arm64.State.setPC,xr,RegFile.read,RegFile.write]
  have dst : f.readReg64 (.gpr 3) = b := by
    cases extra <;> simp [f,t,u,b,armByteTmp,Arm64.State.readReg64,Arm64.State.writeReg64,
      Arm64.State.setMem,Arm64.State.setPC,xr,RegFile.read,RegFile.write]
  have count : xr g 2 = xr s 2 := by
    cases extra <;> simp [g,f,t,u,armByteTmp,Arm64.State.writeReg64,
      Arm64.State.setMem,Arm64.State.setPC,xr,RegFile.read,RegFile.write]
  have ld : A64.Reach c P (body c) (· = u) s := by
    apply armAdvance (s := s) ⟨(by rw [pc]; cases extra <;> decide),live⟩
      (show instrAt c s.pc = some (.ldr .W32 .B8 false (armByteTmp extra) armSrc) by
        rw [pc]; cases extra <;> decide)
    · change P.canRead (evalAddrMode s armSrc).1 1
      rwa [addressSrc]
    · have al : checkAddrSPAligned s armSrc = true := rfl
      simp only [A64.exec, execInstWithSvc, execLdr, al, addressSrc, read, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (s.writeReg .W32 (armByteTmp extra) (s.mem.readSized .B8 false a)).setPC (s.pc+4) = u
      rw [show s.pc+4 = c.base+12 by rw [pc, BitVec.add_assoc]; rfl]
      cases extra <;> simp [u,v,armByteTmp,Memory.readSized,Arm64.State.writeReg,
        Arm64.State.setPC,Arm64.State.writeReg64,
        BitVec.truncate,BitVec.zeroExtend]
    · exact live
  have st : A64.Reach c P (body c) (· = t) u := by
    apply armAdvance (s := u) ⟨(show (body c).mem (c.base+12) by cases extra <;> decide),live⟩
      (show instrAt c (c.base+12) = some (.str .B8 (armByteTmp extra) armByteDst) by cases extra <;> decide)
    · change P.canWrite (evalAddrMode u armByteDst).1 1
      rwa [addressDst]
    · have ok : u.mem.canWrite (evalAddrMode u armByteDst).1 MemWidth.B8.bytes = true := by
        rw [addressDst]
        exact write
      rw [exec_str_eq (by rfl) ok, addressDst, got]
      have next : u.pc+4 = c.base+16 := by
        change c.base+12+4 = _
        rw [BitVec.add_assoc]
        rfl
      change (u.setMem (s.mem.writeSized .B8 b v)).setPC (u.pc+4) = t
      rw [next]
    · exact live
  have upSrc : A64.Reach c P (body c) (· = f) t := by
    apply armAdvance (s := t) ⟨(show (body c).mem (c.base+16) by cases extra <;> decide),live⟩
      (show instrAt c (c.base+16) = some (armInc (.gpr 1) (.gpr 1) 1) by cases extra <;> decide)
      trivial
    · rw [armIncExec,src]
      change (t.writeReg64 (.gpr 1) (a+1)).setPC (c.base+16+4) = _
      rw [BitVec.add_assoc]
      rfl
    · exact live
  have upDst : A64.Reach c P (body c) (· = g) f := by
    apply armAdvance (s := f) ⟨(show (body c).mem (c.base+20) by cases extra <;> decide),live⟩
      (show instrAt c (c.base+20) = some (armInc (.gpr 3) (.gpr 3) 1) by cases extra <;> decide)
      trivial
    · rw [armIncExec,dst]
      change (f.writeReg64 (.gpr 3) (b+1)).setPC (c.base+20+4) = _
      rw [BitVec.add_assoc]
      rfl
    · exact live
  have dec : A64.Reach c P (body c) (· = armMemcpyNext extra s) g := by
    apply armAdvance (s := g) ⟨(show (body c).mem (c.base+24) by cases extra <;> decide),live⟩
      (show instrAt c (c.base+24) = some armDec by cases extra <;> decide) trivial
    · rw [armDecExec,count]
      change (g.writeReg64 (.gpr 2) (xr s 2-1)).setPC (c.base+24+4) = _
      rw [BitVec.add_assoc]
      rfl
    · exact live
  exact ld.trans fun _ h => h ▸ st.trans fun _ h' => h' ▸ upSrc.trans fun _ h'' => h'' ▸
    upDst.trans fun _ h''' => h''' ▸ dec


private theorem armMemcpyNext_regs (extra : Bool) (s : Arm64.State) :
    xr (armMemcpyNext extra s) 1 = xr s 1+1 ∧ xr (armMemcpyNext extra s) 3 = xr s 3+1 ∧
    xr (armMemcpyNext extra s) 2 = xr s 2-1 ∧ xr (armMemcpyNext extra s) 30 = xr s 30 := by
  cases extra <;> simp [armMemcpyNext,armByteTmp,xr,Arm64.State.writeReg64,Arm64.State.setMem,
    Arm64.State.setPC,RegFile.read,RegFile.write]

private theorem armMemcpyNext_mem (extra : Bool) (s : Arm64.State) :
    A64.Rel.view (armMemcpyNext extra s).mem = copyByteStep (A64.Rel.view s.mem) (xr s 1) (xr s 3) := by
  change A64.Rel.view (s.mem.writeSized .B8 (xr s 3) ((s.mem.read8 (xr s 1)).zeroExtend 64)) = _
  rw [A64.Rel.view_writeSized]
  have hw : BitVec.ofNat 8 (((s.mem.read8 (xr s 1)).zeroExtend 64).toNat) = s.mem.read8 (xr s 1) := by
    change BitVec.ofNat 8 ((s.mem.read8 (xr s 1)).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (s.mem.read8 (xr s 1)).isLt; omega)]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold copyByteStep
  simp only [writeLE, hw]
  rfl

private theorem armMemcpyNext_mapped (extra : Bool) (s : Arm64.State) {P : NoCompiler.Perm}
    (mapped : Mapped P s.mem) : Mapped P (armMemcpyNext extra s).mem := by
  have mono : MemMono s.mem (armMemcpyNext extra s).mem :=
    memMono_writeSized s.mem .B8 (xr s 3) ((s.mem.read8 (xr s 1)).zeroExtend 64)
  exact ⟨fun x h => mono.canRead1 (mapped.1 x h), fun x h => mono.canWrite1 (mapped.2 x h)⟩

private theorem armMemcpyReturn (extra : Bool) (s : Arm64.State) (P : NoCompiler.Perm)
    (pc : s.pc = (armMemcpy extra).base+32) (live : s.status = .Running)
    (returns : ¬ (body (armMemcpy extra)).mem (xr s 30)) :
    A64.Exec (armMemcpy extra) P (body (armMemcpy extra)) (fun t => t.mem = s.mem) s := by
  have reach : A64.Reach (armMemcpy extra) P (body (armMemcpy extra)) (· = s.setPC (xr s 30)) s := by
    apply armAdvance ⟨(by rw [pc]; cases extra <;> decide),live⟩
      (show instrAt (armMemcpy extra) s.pc = some (.ret (.gpr 30)) by rw [pc]; cases extra <;> decide)
      trivial
    · rw [exec_ret]
      rfl
    · exact live
  exact reach.trans fun _ h => h ▸ .done ⟨fun h => returns h.1,rfl⟩

private theorem armMemcpyBranch (extra : Bool) (P : NoCompiler.Perm) (s : Arm64.State) (n : Nat)
    (bound : n < 2^64) (pc : s.pc = (armMemcpy extra).base+28)
    (live : s.status = .Running) (count : xr s 2 = BitVec.ofNat 64 n) :
    A64.Reach (armMemcpy extra) P (body (armMemcpy extra))
      (· = s.setPC ((armMemcpy extra).base + if n = 0 then 32 else 8)) s := by
  apply armAdvance (s := s) ⟨(by rw [pc]; cases extra <;> decide),live⟩
    (show instrAt (armMemcpy extra) s.pc = some (.cbz .W64 true (.gpr 2) (-20)) by rw [pc]; cases extra <;> decide)
    trivial
  · rw [exec_cbz]
    have rc : s.readReg .W64 (.gpr 2) = xr s 2 := rfl
    rw [rc,count,pc]
    by_cases hn : n = 0
    · simp [hn,Arm64.State.advancePC,pc,BitVec.add_assoc,Arm64.State.setPC]
    · have hn' : BitVec.ofNat 64 n ≠ 0#64 := by
        intro e
        apply hn
        have h := congrArg BitVec.toNat e
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, BitVec.toNat_zero] using h
      have target : (armMemcpy extra).base + 28#64 + 18446744073709551596#64 = (armMemcpy extra).base+8#64 := by
        cases extra <;> decide
      simp [hn,hn',target]
  · exact live

private theorem armMemcpyLoop (extra : Bool) (P : NoCompiler.Perm) (n : Nat) (s : Arm64.State)
    (bound : n < 2^64) (count : xr s 2 = BitVec.ofNat 64 n)
    (pc : s.pc = (armMemcpy extra).base + if n = 0 then 32 else 8)
    (live : s.status = .Running) (returns : ¬ (body (armMemcpy extra)).mem (xr s 30))
    (mapped : Mapped P s.mem) (access : memcpyAccess P (xr s 1) (xr s 3) n) :
    A64.Exec (armMemcpy extra) P (body (armMemcpy extra))
      (fun t => A64.Rel.view t.mem = copyForward (A64.Rel.view s.mem) (xr s 1) (xr s 3) n) s := by
  induction n generalizing s with
  | zero =>
    apply Core.Exec.mono (fun t h => ?_) (armMemcpyReturn extra s P pc live returns)
    rw [h]
    rfl
  | succ n ih =>
    have start : s.pc = (armMemcpy extra).base+8 := by simpa using pc
    obtain ⟨rd,wr⟩ := access 0 (by omega)
    change P.canRead (xr s 1 + 0#64) 1 at rd
    change P.canWrite (xr s 3 + 0#64) 1 at wr
    rw [BitVec.add_zero] at rd wr
    let u := armMemcpyNext extra s
    let t := u.setPC ((armMemcpy extra).base + if n = 0 then 32 else 8)
    obtain ⟨src,dst,cnt,link⟩ := armMemcpyNext_regs extra s
    have count' : xr u 2 = BitVec.ofNat 64 n := by
      rw [show xr u 2 = _ from cnt,count,BitVec.ofNat_add]
      bv_omega
    have next := ih t (by omega) count' rfl live (link.symm ▸ returns)
      (armMemcpyNext_mapped extra s mapped)
      (by change memcpyAccess P (xr u 1) (xr u 3) n; rw [src,dst]; exact memcpyAccess_tail access)
    have effect : copyForward (A64.Rel.view t.mem) (xr t 1) (xr t 3) n =
        copyForward (A64.Rel.view s.mem) (xr s 1) (xr s 3) (n+1) := by
      change copyForward (A64.Rel.view u.mem) (xr u 1) (xr u 3) n = _
      rw [armMemcpyNext_mem,src,dst]
      rfl
    exact (armMemcpyIteration extra P s start live mapped rd wr).trans fun _ h => h ▸
      (armMemcpyBranch extra P u n (by omega) rfl live count').trans fun _ eq => eq ▸
        (show A64.Exec _ _ _ _ t from effect ▸ next)


private theorem armMemcpyExec (extra : Bool) (P : NoCompiler.Perm) (s : Arm64.State)
    (pc : s.pc = (armMemcpy extra).base) (live : s.status = .Running)
    (returns : ¬ (body (armMemcpy extra)).mem (xr s 30))
    (mapped : Mapped P s.mem) (access : memcpyAccess P (xr s 1) (xr s 0) (xr s 2).toNat) :
    A64.Exec (armMemcpy extra) P (body (armMemcpy extra))
      (fun t => A64.Rel.view t.mem = copyForward (A64.Rel.view s.mem) (xr s 1) (xr s 0) (xr s 2).toNat) s := by
  let n := (xr s 2).toNat
  let u := (s.writeReg64 (.gpr 3) (xr s 0)).setPC ((armMemcpy extra).base+4)
  let t := u.setPC ((armMemcpy extra).base+ if n = 0 then 32 else 8)
  have init : A64.Reach (armMemcpy extra) P (body (armMemcpy extra)) (· = u) s := by
    apply armAdvance ⟨(by rw [pc]; cases extra <;> decide),live⟩
      (show instrAt (armMemcpy extra) s.pc = some (armInc (.gpr 3) (.gpr 0) 0) by rw [pc]; cases extra <;> decide)
      trivial
    · rw [armIncExec]
      change (s.writeReg64 (.gpr 3) (xr s 0 + 0#64)).setPC (s.pc+4) = _
      rw [BitVec.add_zero,pc]
    · exact live
  have guard : A64.Reach (armMemcpy extra) P (body (armMemcpy extra)) (· = t) u := by
    apply armAdvance (s := u)
      ⟨(show (body (armMemcpy extra)).mem ((armMemcpy extra).base+4) by cases extra <;> decide),live⟩
      (show instrAt (armMemcpy extra) ((armMemcpy extra).base+4) = some (.cbz .W64 false (.gpr 2) 28) by
        cases extra <;> decide) trivial
    · rw [exec_cbz]
      have cnt : u.readReg .W64 (.gpr 2) = xr s 2 := by
        simp [u,xr,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg64,
          Arm64.State.setPC,RegFile.read,RegFile.write]
      rw [cnt]
      have zero : xr s 2 = 0#64 ↔ n = 0 := by
        change xr s 2 = 0#64 ↔ (xr s 2).toNat = 0
        constructor
        · intro h
          rw [h]
          rfl
        · intro h
          exact BitVec.eq_of_toNat_eq h
      by_cases hn : n = 0
      · rw [zero.mpr hn]
        simp [hn, t, u, Arm64.State.setPC, BitVec.add_assoc]
      · have h : xr s 2 ≠ 0#64 := fun e => hn (zero.mp e)
        simp [h, hn, t, u, Arm64.State.setPC, Arm64.State.advancePC, BitVec.add_assoc]
    · exact live
  have src : xr t 1 = xr s 1 := by simp [t,u,xr,Arm64.State.writeReg64,Arm64.State.setPC,RegFile.read,RegFile.write]
  have dst : xr t 3 = xr s 0 := by simp [t,u,xr,Arm64.State.writeReg64,Arm64.State.setPC,RegFile.read,RegFile.write]
  have link : xr t 30 = xr s 30 := by simp [t,u,xr,Arm64.State.writeReg64,Arm64.State.setPC,RegFile.read,RegFile.write]
  have count : xr t 2 = BitVec.ofNat 64 n := by
    rw [show xr t 2 = xr s 2 by simp [t,u,xr,Arm64.State.writeReg64,Arm64.State.setPC,RegFile.read,RegFile.write]]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have run := armMemcpyLoop extra P n t (xr s 2).isLt count rfl live (link.symm ▸ returns)
    mapped (by rwa [src,dst])
  have eq : copyForward (A64.Rel.view t.mem) (xr t 1) (xr t 3) n =
      copyForward (A64.Rel.view s.mem) (xr s 1) (xr s 0) n := by rw [src,dst]; rfl
  exact init.trans fun _ h => h ▸ guard.trans fun _ h' => h' ▸
    (show A64.Exec _ _ _ _ t from eq ▸ run)


private def armMemcpyElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "aarch64-memcpy-right.elf"
    else deployment_elf "aarch64-memcpy-left.elf"
  (parseElfWith LinuxA64.pageRules 183 bytes).getD (if extra then armRight else armLeft)

private theorem armMemcpyBound (extra : Bool) :
    codeCheck (armMemcpyElf extra) (armMemcpy extra) = true := by cases extra <;> decide +kernel

private def armMemcpyEntry (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (src dst count link : Word) : Arm64.State :=
  let s := LinuxA64.initial (armMemcpyElf extra) input choice
  let s := s.writeReg64 (.gpr 0) dst
  let s := s.writeReg64 (.gpr 1) src
  let s := s.writeReg64 (.gpr 2) count
  s.writeReg64 (.gpr 30) link

private def armMemcpyGrant (src dst count : Word) : NoCompiler.Perm :=
  ⟨[⟨src,count.toNat⟩], [⟨dst,count.toNat⟩]⟩

private theorem armMemcpyHardware (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (_legal : (LinuxA64.target testPolicy (armMemcpyElf extra)).legal input choice)
    (src dst count link : Word) {svc : Arm64.State → Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc) :
    let s := armMemcpyEntry extra input choice src dst count link
    Linux.GrantFits (armMemcpyElf extra) choice.toLayout (armMemcpyGrant src dst count) →
    ¬ (body (armMemcpy extra)).mem link →
    ∀ t, A64.HwRun svc (body (armMemcpy extra)) s t → ¬ InD (body (armMemcpy extra)) t →
      A64.Rel.Run (armMemcpy extra) (body (armMemcpy extra)) s t ∧
      A64.Rel.view t.mem = copyForward (A64.Rel.view s.mem) src dst count.toNat := by
  intro s fits ret t run final
  let P := armMemcpyGrant src dst count
  have mapped : Mapped P s.mem :=
    LinuxA64.mapped (fun _ h => fits.pageReadable h) (fun _ h => fits.pageWritable h)
  have atEntry : s.pc = (armMemcpy extra).base := by cases extra <;> rfl
  have safe := armMemcpyExec extra P s atEntry rfl ret mapped
    (memcpyRegionAccess src dst _ count.isLt)
  have codeProtected : Protected (armMemcpy extra) P := by
    intro x wr inCode
    have good := codeCheck_exec (armMemcpyBound extra) inCode
    simp only [Elf.execByte, Bool.and_eq_true] at good
    have page := fits.pageWritable wr
    simp [Linux.pageWrite, Linux.pageExec, good.1] at page
  have loaded := LinuxA64.loaded (armMemcpyBound extra) input choice.toLayout
  exact ⟨armRunOfHardware handler safe loaded codeProtected run final,
    A64.Exec.hw_final handler safe loaded codeProtected run final⟩

private theorem armMemcpyRightEffect {P : NoCompiler.Perm} {s r : Arm64.State}
    (atEntry : s.pc = rightBase) (entry : A64.Rel.RelEntry (body armMemcpyL) (body armMemcpyR) s)
    (mapped : Mapped P s.mem) (access : memcpyAccess P (xr s 1) (xr s 0) (xr s 2).toNat)
    (right : A64.Rel.Run armMemcpyR (body armMemcpyR) s r) :
    A64.Rel.view r.mem = copyForward (A64.Rel.view s.mem) (xr s 1) (xr s 0) (xr s 2).toNat := by
  let common := s.setPC leftBase
  have safe := armMemcpyExec false P common rfl entry.live entry.retL mapped access
  obtain ⟨l, runL, effectL⟩ := Core.Exec.run_exists (fun _ _ step => A64.Rel.step_top step) safe
  have pre : A64.Rel.Pre armMemcpyCert common := by simp [A64.Rel.Pre, NoCompiler.Rel.Gen.Pre, armMemcpyCert, memcpyCert]
  have start : common.setPC rightBase = s := by cases s; simp_all [common,Arm64.State.setPC]
  have runR : A64.Rel.Run armMemcpyR (body armMemcpyR) (common.setPC rightBase) r := by
    rw [start]
    exact right
  have obs := armMemcpyChecked common l r
    ⟨rfl, ⟨entry.live,entry.retL,entry.retR,entry.retAligned⟩, pre⟩ runL runR
  have same : A64.Rel.view l.mem = A64.Rel.view r.mem := by
    funext x
    apply obs.2.2.2
    simp [A64.Rel.obsOf, armMemcpyCert, memcpyCert, A64.Spec.stackRegion, Region.mem]
  exact same.symm.trans effectL

private def armMemcpyRightTyped : A64.Fn :=
  let sig := memcpySig 0 1 2
  let regVar := A64.keptRegs.zipIdx.map fun (r, i) => (r, 10+i)
  let kept := regVar.map fun (r,v) => (r, Typed.IExpr.var v)
  let done : A64.Ty := { regs := kept ++ [(0,.var 0)], facts := [] }
  let entry := { done with regs := done.regs ++ [(1,.var 1),(2,.var 2)] }
  let start := { entry with regs := (3,.var 0) :: entry.regs }
  let k : Typed.IExpr := .var 3
  let offset := (Typed.IExpr.var 2).sub k
  let src := (Typed.IExpr.var 1).add offset
  let dst := (Typed.IExpr.var 0).add offset
  let loop (sp dp n : Typed.IExpr) : A64.Ty :=
    { done with
      regs := done.regs ++ [(1,sp),(2,n),(3,dp)]
      facts := [.le (.lit 1) k,.le k (.var 2)] }
  let nextSrc := src.add (.lit 1)
  let nextDst := dst.add (.lit 1)
  { sig := sig, entry := rightBase, size := 9, regVar := regVar, fresh := 32,
    loops := [{ head := 2,last := 7,vars := [3],meas := k }],
    types := [(0,entry),(1,start),(2,loop src dst k),(3,loop src dst k),(4,loop src dst k),
      (5,loop nextSrc dst k),(6,loop nextSrc nextDst k),(7,loop nextSrc nextDst (k.sub (.lit 1))),(8,done)] }

private theorem armMemcpyRightSafe (T : Typed.TokEnv) :
    A64.Meets armMemcpyR (body armMemcpyR) rightBase T armMemcpyRightTyped.sig :=
  A64.Fn.check_sound armMemcpyRightTyped armMemcpyR T (by decide +kernel)

/-- Variable-length AArch64 copy, using the existing relational certificate
to establish the right effect at its own loaded layout. -/
theorem armMemcpyIndependent (inputL inputR : Linux.Input) (left right : LinuxA64.Choice)
    (legalL : (LinuxA64.target testPolicy (armMemcpyElf false)).legal inputL left)
    (_legalR : (LinuxA64.target testPolicy (armMemcpyElf true)).legal inputR right)
    (srcL srcR dstL dstR count linkL linkR : Word) {svc : Arm64.State → Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc)
    (T : Typed.TokEnv) (args : Typed.Val × Typed.TokFp) :
    let sL := armMemcpyEntry false inputL left srcL dstL count linkL
    let sR := armMemcpyEntry true inputR right srcR dstR count linkR
    let n := count.toNat
    Linux.GrantFits (armMemcpyElf false) left.toLayout (armMemcpyGrant srcL dstL count) →
    Linux.GrantFits (armMemcpyElf true) right.toLayout (armMemcpyGrant srcR dstR count) →
    Linux.GrantFits (armMemcpyElf true) right.toLayout ((A64.Sig.spec armMemcpyRightTyped.sig T).perm args sR) →
    A64.Entry (body armMemcpyR) rightBase sR → A64.Sig.Pre armMemcpyRightTyped.sig T args.1 args.2 sR →
    ¬ (body armMemcpyL).mem linkL → ¬ (body armMemcpyR).mem linkR →
    ¬ (body armMemcpyL).mem linkR → aligned linkR 4 →
    (∀ i < n, ∀ j < n, srcL + BitVec.ofNat 64 i ≠ dstL + BitVec.ofNat 64 j) →
    (∀ i < n, ∀ j < n, srcR + BitVec.ofNat 64 i ≠ dstR + BitVec.ofNat 64 j) →
    BytesAgree (A64.Rel.view sL.mem) (A64.Rel.view sR.mem) srcL srcR n →
    ∀ l r, A64.HwRun svc (body armMemcpyL) sL l → A64.HwRun svc (body armMemcpyR) sR r →
      ¬ InD (body armMemcpyL) l → ¬ InD (body armMemcpyR) r →
      BytesAgree (A64.Rel.view l.mem) (A64.Rel.view r.mem) dstL dstR n ∧
      (∀ x, ¬ (Region.mk dstL n).mem x → l.mem.read8 x = sL.mem.read8 x) ∧
      (∀ x, ¬ (Region.mk dstR n).mem x → r.mem.read8 x = sR.mem.read8 x) := by
  intro sL sR n fitsL fitsR typedFits entryR preR retL retR replay link sepL sepR same l r runL runR endL endR
  obtain ⟨_, effectL⟩ := armMemcpyHardware false inputL left legalL srcL dstL count linkL handler fitsL retL l runL endL
  have protectedR : Protected armMemcpyR ((A64.Sig.spec armMemcpyRightTyped.sig T).perm args sR) := by
    intro x wr inCode
    have good := codeCheck_exec (armMemcpyBound true) inCode
    simp only [Elf.execByte, Bool.and_eq_true] at good
    have page := typedFits.pageWritable wr
    simp [Linux.pageWrite, Linux.pageExec, good.1] at page
  have mappedR : Mapped ((A64.Sig.spec armMemcpyRightTyped.sig T).perm args sR) sR.mem :=
    LinuxA64.mapped (fun _ h => typedFits.pageReadable h) (fun _ h => typedFits.pageWritable h)
  have safeR := armMemcpyRightSafe T args sR entryR preR mappedR protectedR
  have relR := armRunOfHardware handler safeR
    (LinuxA64.loaded (armMemcpyBound true) inputR right.toLayout) protectedR runR endR
  have mapped : Mapped (armMemcpyGrant srcR dstR count) sR.mem :=
    LinuxA64.mapped (fun _ h => fitsR.pageReadable h) (fun _ h => fitsR.pageWritable h)
  have entry : A64.Rel.RelEntry (body armMemcpyL) (body armMemcpyR) sR :=
    ⟨rfl,replay,retR,link⟩
  have effectR := armMemcpyRightEffect rfl entry mapped
    (memcpyRegionAccess srcR dstR _ count.isLt) relR
  change A64.Rel.view r.mem = copyForward (A64.Rel.view sR.mem) srcR dstR n at effectR
  change BytesAgree (A64.Rel.view l.mem) (A64.Rel.view r.mem) dstL dstR n ∧
    (∀ x, ¬ (Region.mk dstL n).mem x → A64.Rel.view l.mem x = A64.Rel.view sL.mem x) ∧
    (∀ x, ¬ (Region.mk dstR n).mem x → A64.Rel.view r.mem x = A64.Rel.view sR.mem x)
  have bound := Nat.le_of_lt count.isLt
  rw [effectL, effectR, copyForward_eq_copyBytes _ _ _ bound sepL,
    copyForward_eq_copyBytes _ _ _ bound sepR]
  exact ⟨same.copyBytes bound, fun _ => copyBytes_outside, fun _ => copyBytes_outside⟩


private def armSumAddr : AddrMode := .PostIndex (.gpr 8) 8
private def armSumLoad : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9) armSumAddr
private def armSumDec : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 1 false
private def armSumAdd : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 0) (.gpr 9) (.gpr 0) .LSL 0

private theorem word_view (m : Arm64.Memory) (p : Word) :
    read64 (A64.Rel.view m) p = m.read64 p := by
  unfold read64
  rw [A64.Rel.readLE_view8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private def armSumNext (s : Arm64.State) : Arm64.State :=
  let value := s.mem.read64 (xr s 8)
  let t := (s.writeReg64 (.gpr 8) (xr s 8+8)).writeReg64 (.gpr 9) value
  let t := (t.writeReg64 (.gpr 1) (xr s 1-1)).writeReg64 (.gpr 0) (xr s 0+value)
  t.setPC (leftBase+24)

private theorem armSumIteration (P : NoCompiler.Perm) (s : Arm64.State)
    (inside : s.pc = leftBase+12) (live : s.status = .Running)
    (mapped : Mapped P s.mem) (rd : P.canRead (xr s 8) 8) :
    A64.Reach armSumL P (body armSumL) (· = armSumNext s) s := by
  let p := xr s 8
  let v := s.mem.read64 p
  let u := ((s.writeReg64 (.gpr 8) (p+8)).writeReg64 (.gpr 9) v).setPC (leftBase+16)
  let t := (u.writeReg64 (.gpr 1) (xr s 1-1)).setPC (leftBase+20)
  have address : evalAddrMode s armSumAddr = (p,some (.gpr 8,p+8)) := by
    simp [armSumAddr,evalAddrMode,Arm64.State.readReg64,xr,p]
  have readable : s.mem.canRead p 8 = true :=
    canRead_of_bytes _ _ _ (fun i hi => mapped.1 _ (rd i hi))
  have ld : A64.Reach armSumL P (body armSumL) (· = u) s := by
    apply armAdvance ⟨(by rw [inside]; decide),live⟩
      (show instrAt armSumL s.pc = some armSumLoad by rw [inside]; decide)
    · change P.canRead (evalAddrMode s armSumAddr).1 8
      rwa [address]
    · change A64.exec (.ldr .W64 .X64 false (.gpr 9) armSumAddr) s = _
      rw [exec_ldr]
      have al : checkAddrSPAligned s armSumAddr = true := rfl
      simp only [execLdr, al,address,readable,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      change (((s.writeReg64 (.gpr 8) (p+8)).writeReg64 (.gpr 9) v).setPC (s.pc+4)) = _
      rw [inside]
      rfl
    · exact live
  have dec : A64.Reach armSumL P (body armSumL) (· = t) u := by
    apply armAdvance (s := u) ⟨(show (body armSumL).mem (leftBase+16) by decide),live⟩
      (show instrAt armSumL (leftBase+16) = some armSumDec by decide) trivial
    · have cnt : xr u 1 = xr s 1 := by
        simp [u,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write]
      change (u.writeReg64 (.gpr 1) (AddWithCarry64 (xr u 1) (~~~1#64) true).1).advancePC = t
      rw [A64.Rel.awc64_sub,cnt]
      rfl
    · exact live
  have add : A64.Reach armSumL P (body armSumL) (· = armSumNext s) t := by
    apply armAdvance (s := t) ⟨(show (body armSumL).mem (leftBase+20) by decide),live⟩
      (show instrAt armSumL (leftBase+20) = some armSumAdd by decide) trivial
    · have got : xr t 9 = v := by
        simp [t,u,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write]
      have prior : xr t 0 = xr s 0 := by
        simp [t,u,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write]
      unfold armSumAdd
      rw [exec_addSubShift]
      simp only [Nat.zero_mod,BitVec.shiftLeft_zero]
      change (t.writeReg64 (.gpr 0) (AddWithCarry64 (xr t 9) (xr t 0) false).1).advancePC = _
      rw [awc_add,got,prior,BitVec.add_comm v]
      rfl
    · exact live
  exact ld.trans fun _ e => e ▸ dec.trans fun _ e' => e' ▸ add

private theorem armSumReturn (P : NoCompiler.Perm) (s : Arm64.State)
    (pc : s.pc = leftBase+28 ∨ s.pc = leftBase+36) (live : s.status = .Running)
    (returns : ¬ (body armSumL).mem (xr s 30)) :
    A64.Exec armSumL P (body armSumL) (fun t => xr t 0 = xr s 0) s := by
  have step : A64.Reach armSumL P (body armSumL) (· = s.setPC (xr s 30)) s := by
    apply armAdvance ⟨(by rcases pc with h|h <;> rw [h] <;> decide),live⟩
      (show instrAt armSumL s.pc = some (.ret (.gpr 30)) by rcases pc with h|h <;> rw [h] <;> decide)
      trivial
    · rw [exec_ret]
      rfl
    · exact live
  exact step.trans fun _ h => h ▸ .done ⟨fun h => returns h.1,rfl⟩

private theorem armSumLoop (P : NoCompiler.Perm) (n : Nat) (s : Arm64.State)
    (bound : n < 2^64) (count : xr s 1 = BitVec.ofNat 64 n)
    (pc : s.pc = leftBase + if n = 0 then 28 else 12)
    (live : s.status = .Running) (returns : ¬ (body armSumL).mem (xr s 30))
    (mapped : Mapped P s.mem) (access : sumAccess P (xr s 8) n) :
    A64.Exec armSumL P (body armSumL)
      (fun t => xr t 0 = sumWords (A64.Rel.view s.mem) (xr s 8) (xr s 0) n) s := by
  induction n generalizing s with
  | zero => exact armSumReturn P s (.inl pc) live returns
  | succ n ih =>
    let u := armSumNext s
    let t := u.setPC (leftBase + if n = 0 then 28 else 12)
    obtain ⟨_,rd⟩ := access 0 (by omega)
    change P.canRead (xr s 8+0#64) 8 at rd
    rw [BitVec.add_zero] at rd
    have step := armSumIteration P s (by simpa using pc) live mapped rd
    have count' : xr u 1 = BitVec.ofNat 64 n := by
      have h : xr u 1 = xr s 1-1 := by
        simp [u,armSumNext,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write]
      rw [h,count,BitVec.ofNat_add]
      bv_omega
    have src : xr t 8 = xr s 8+8 := by
      simp [t,u,armSumNext,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write]
    have total : xr t 0 = xr s 0 + s.mem.read64 (xr s 8) := by
      simp [t,u,armSumNext,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write]
    have link : xr t 30 = xr s 30 := by
      simp [t,u,armSumNext,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write]
    have branch : A64.Reach armSumL P (body armSumL) (· = t) u := by
      apply armAdvance (s := u) ⟨(show (body armSumL).mem (leftBase+24) by decide),live⟩
        (show instrAt armSumL (leftBase+24) = some (.cbz .W64 true (.gpr 1) (-12)) by decide) trivial
      · rw [exec_cbz,show u.readReg .W64 (.gpr 1) = xr u 1 from rfl,count']
        by_cases hn : n = 0
        · simp [hn,u,t,armSumNext,Arm64.State.advancePC,Arm64.State.setPC,leftBase]
        · have nz : BitVec.ofNat 64 n ≠ 0#64 := by
            intro h
            apply hn
            have v := congrArg BitVec.toNat h
            simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),BitVec.toNat_zero] using v
          simp [hn,nz,u,t,armSumNext,Arm64.State.setPC,leftBase]
      · exact live
    have tail := ih t (by omega) count' rfl live (link.symm ▸ returns) mapped
      (by rw [src]; exact sumAccess_tail access)
    have effect : sumWords (A64.Rel.view t.mem) (xr t 8) (xr t 0) n =
        sumWords (A64.Rel.view s.mem) (xr s 8) (xr s 0) (n+1) := by
      rw [src,total,← word_view]
      rfl
    exact step.trans fun _ e => e ▸ branch.trans fun _ h => h ▸ (show A64.Exec _ _ _ _ t from effect ▸ tail)


private theorem armSumExec (P : NoCompiler.Perm) (s : Arm64.State)
    (pc : s.pc = leftBase) (live : s.status = .Running)
    (returns : ¬ (body armSumL).mem (xr s 30))
    (mapped : Mapped P s.mem) (access : sumAccess P (xr s 0) (xr s 1).toNat) :
    A64.Exec armSumL P (body armSumL)
      (fun t => xr t 0 = sumWords (A64.Rel.view s.mem) (xr s 0) 0 (xr s 1).toNat) s := by
  let n := (xr s 1).toNat
  let u := s.setPC (leftBase + if n = 0 then 32 else 4)
  have guard : A64.Reach armSumL P (body armSumL) (· = u) s := by
    apply armAdvance (s := s) ⟨(by rw [pc]; decide),live⟩
      (show instrAt armSumL s.pc = some (.cbz .W64 false (.gpr 1) 32) by rw [pc]; decide) trivial
    · rw [exec_cbz,show s.readReg .W64 (.gpr 1) = xr s 1 from rfl]
      have z : xr s 1 = 0#64 ↔ n = 0 := by
        change xr s 1 = 0#64 ↔ (xr s 1).toNat = 0
        constructor
        · intro h
          rw [h]
          rfl
        · intro h
          exact BitVec.eq_of_toNat_eq h
      by_cases hn : n = 0
      · simp [z.mpr hn,hn,u,pc]
      · have h : xr s 1 ≠ 0#64 := fun e => hn (z.mp e)
        simp [h,hn,u,pc,Arm64.State.advancePC,Arm64.State.setPC]
    · exact live
  let zero : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0) 0 0
  by_cases hn : n = 0
  · let t := (u.writeReg64 (.gpr 0) 0).setPC (leftBase+36)
    have setZero : A64.Reach armSumL P (body armSumL) (· = t) u := by
      have pu : u.pc = leftBase+32 := by simp [u,hn,Arm64.State.setPC]
      apply armAdvance (s := u) ⟨(by rw [pu]; decide),live⟩
        (show instrAt armSumL u.pc = some zero by rw [pu]; decide) trivial
      · change A64.exec (.moveWide .W64 .MOVZ (.gpr 0) 0 0) u = _
        rw [exec_movz]
        change (u.writeReg64 (.gpr 0) 0).setPC (u.pc+4) = _
        rw [pu]
        rfl
      · exact live
    have link : xr t 30 = xr s 30 := by
      simp [t,u,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write]
    have tail := armSumReturn P t (.inr rfl) live (link.symm ▸ returns)
    have value : xr t 0 = sumWords (A64.Rel.view s.mem) (xr s 0) 0 n := by
      simp [t,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write,hn,sumWords]
    exact guard.trans fun _ e => e ▸ setZero.trans fun _ e' => e' ▸
      (show A64.Exec _ _ _ _ t from value ▸ tail)
  · let a := (u.writeReg64 (.gpr 8) (xr s 0)).setPC (leftBase+8)
    let t := (a.writeReg64 (.gpr 0) 0).setPC (leftBase+12)
    have init : A64.Reach armSumL P (body armSumL) (· = a) u := by
      have pu : u.pc = leftBase+4 := by simp [u,hn,Arm64.State.setPC]
      apply armAdvance (s := u) ⟨(by rw [pu]; decide),live⟩
        (show instrAt armSumL u.pc = some (armInc (.gpr 8) (.gpr 0) 0) by rw [pu]; decide) trivial
      · rw [armIncExec]
        change (u.writeReg64 (.gpr 8) (xr s 0 + 0#64)).setPC (u.pc+4) = _
        rw [BitVec.add_zero,pu]
        rfl
      · exact live
    have setZero : A64.Reach armSumL P (body armSumL) (· = t) a := by
      apply armAdvance (s := a) ⟨(show (body armSumL).mem (leftBase+8) by decide),live⟩
        (show instrAt armSumL (leftBase+8) = some zero by decide) trivial
      · change A64.exec (.moveWide .W64 .MOVZ (.gpr 0) 0 0) a = _
        rw [exec_movz]
        rfl
      · exact live
    have src : xr t 8 = xr s 0 := by
      simp [t,a,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write]
    have count : xr t 1 = BitVec.ofNat 64 n := by
      change xr s 1 = BitVec.ofNat 64 (xr s 1).toNat
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    have link : xr t 30 = xr s 30 := by
      simp [t,a,u,xr,Arm64.State.setPC,Arm64.State.writeReg64,RegFile.read,RegFile.write]
    have tail := armSumLoop P n t (xr s 1).isLt count (by simp [hn,t,Arm64.State.setPC]) live
      (link.symm ▸ returns) mapped (by rwa [src])
    have value : sumWords (A64.Rel.view t.mem) (xr t 8) (xr t 0) n =
        sumWords (A64.Rel.view s.mem) (xr s 0) 0 n := by
      rw [src]
      rfl
    exact guard.trans fun _ e => e ▸ init.trans fun _ e' => e' ▸ setZero.trans fun _ e'' => e'' ▸
      (show A64.Exec _ _ _ _ t from value ▸ tail)


private def armSumRightTyped : A64.Fn :=
  let contract := TypedTests.A64Sum.sig
  let kept := TypedTests.A64Sum.kept
  let ρ := TypedTests.A64Sum.ρ
  let n := TypedTests.A64Sum.n
  let k := TypedTests.A64Sum.k
  let entry : A64.Ty := TypedTests.A64Sum.entryTy
  let atIndex (i : Typed.IExpr) : A64.Ty :=
    { regs := kept ++ [(0,ρ),(1,n),(8,i)], facts := [.dvd 8 ρ,.le (.lit 1) k,.le k n] }
  let before := atIndex (n.sub k)
  let afterIndex := (n.sub k).add (.lit 1)
  let after := atIndex afterIndex
  { sig := contract, entry := rightBase, size := 12, regVar := TypedTests.A64Sum.regVar,
    loops := [{ head := 3, last := 7, vars := [2], meas := k }], fresh := 30,
    types := [
      (0,entry), (1,{ entry with facts := .not (.dvd (2^64) n) :: entry.facts }),
      (2,{ entry with regs := (8,.lit 0) :: entry.regs, facts := .not (.dvd (2^64) n) :: entry.facts }),
      (3,before), (4,before), (5,after), (6,after),
      (7,{ after with flags := some { sub := true, a := n, b := afterIndex } }),
      (8,{ regs := kept, facts := [] }), (9,{ regs := kept ++ [(0,.var 27)], facts := [] }),
      (10,{ regs := kept, facts := [] }), (11,{ regs := kept ++ [(0,.lit 0)], facts := [] })] }

private theorem armSumRightSafe (T : Typed.TokEnv) :
    A64.Meets armSumR (body armSumR) rightBase T armSumRightTyped.sig :=
  A64.Fn.check_sound armSumRightTyped armSumR T (by decide +kernel)

private def armSumElf (extra : Bool) : Elf :=
  let bytes := if extra then deployment_elf "aarch64-sum-right.elf"
    else deployment_elf "aarch64-sum-left.elf"
  (parseElfWith LinuxA64.pageRules 183 bytes).getD (if extra then armRight else armLeft)

private theorem armSumBound (extra : Bool) :
    codeCheck (armSumElf extra) (if extra then armSumR else armSumL) = true := by
  cases extra <;> decide +kernel

private def armSumEntry (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (src count link : Word) : Arm64.State :=
  let s := LinuxA64.initial (armSumElf extra) input choice
  let s := s.writeReg64 (.gpr 0) src
  let s := s.writeReg64 (.gpr 1) count
  s.writeReg64 (.gpr 30) link

private theorem armSumRightValue {P : NoCompiler.Perm} {s r : Arm64.State}
    (atEntry : s.pc = rightBase) (entry : A64.Rel.RelEntry (body armSumL) (body armSumR) s)
    (mapped : Mapped P s.mem) (access : sumAccess P (xr s 0) (xr s 1).toNat)
    (right : A64.Rel.Run armSumR (body armSumR) s r) :
    xr r 0 = sumWords (A64.Rel.view s.mem) (xr s 0) 0 (xr s 1).toNat := by
  let common := s.setPC leftBase
  have safe := armSumExec P common rfl entry.live entry.retL mapped access
  obtain ⟨l, runL, effectL⟩ := Core.Exec.run_exists (fun _ _ step => A64.Rel.step_top step) safe
  have pre : A64.Rel.Pre armSumCert common := by
    simp [A64.Rel.Pre, NoCompiler.Rel.Gen.Pre, armSumCert, RelTests.A64Basic.X]
  have start : common.setPC rightBase = s := by cases s; simp_all [common,Arm64.State.setPC]
  have runR : A64.Rel.Run armSumR (body armSumR) (common.setPC rightBase) r := by
    rwa [start]
  have obs := armSumChecked common l r
    ⟨rfl,⟨entry.live,entry.retL,entry.retR,entry.retAligned⟩,pre⟩ runL runR
  have out : xr l 0 = xr r 0 := obs.2.2.1 0 (by decide)
  exact out.symm.trans effectL

/-- The two linked AArch64 sums return the same word when their independently
mapped input windows represent the same data. The right execution uses the
checked indexed-loop signature and the ordinary relational certificate. -/
theorem armSumIndependentHardware (inputL inputR : Linux.Input) (left right : LinuxA64.Choice)
    (_legalL : (LinuxA64.target testPolicy (armSumElf false)).legal inputL left)
    (_legalR : (LinuxA64.target testPolicy (armSumElf true)).legal inputR right)
    (srcL srcR count linkL linkR : Word) (P : NoCompiler.Perm)
    (T : Typed.TokEnv) (args : Typed.Val × Typed.TokFp) {svc : Arm64.State → Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc) :
    let sL := armSumEntry false inputL left srcL count linkL
    let sR := armSumEntry true inputR right srcR count linkR
    let PR := (A64.Sig.spec armSumRightTyped.sig T).perm args sR
    Linux.GrantFits (armSumElf false) left.toLayout P →
    Linux.GrantFits (armSumElf true) right.toLayout PR →
    sumAccess P srcL count.toNat → sumAccess PR srcR count.toNat →
    ¬ (body armSumL).mem linkL → ¬ (body armSumL).mem linkR →
    A64.Entry (body armSumR) rightBase sR → A64.Sig.Pre armSumRightTyped.sig T args.1 args.2 sR →
    BytesAgree (A64.Rel.view sL.mem) (A64.Rel.view sR.mem) srcL srcR (8*count.toNat) →
    ∀ l r, A64.HwRun svc (body armSumL) sL l → A64.HwRun svc (body armSumR) sR r →
      ¬ InD (body armSumL) l → ¬ InD (body armSumR) r →
      xr l 0 = xr r 0 := by
  intro sL sR PR fitsL fitsR accessL accessR retL retR entry pre data l r runL runR endL endR
  have mappedL : Mapped P sL.mem :=
    LinuxA64.mapped (fun _ h => fitsL.pageReadable h) (fun _ h => fitsL.pageWritable h)
  have mappedR : Mapped PR sR.mem :=
    LinuxA64.mapped (fun _ h => fitsR.pageReadable h) (fun _ h => fitsR.pageWritable h)
  have protects {elf : Elf} {layout : Linux.Layout} {c : Code} {P : NoCompiler.Perm}
      (bound : codeCheck elf c = true) (fits : Linux.GrantFits elf layout P) : Protected c P := by
    intro x wr inCode
    have good := codeCheck_exec bound inCode
    simp only [Elf.execByte, Bool.and_eq_true] at good
    have page := fits.pageWritable wr
    simp [Linux.pageWrite, Linux.pageExec, good.1] at page
  have protectionL := protects (armSumBound false) fitsL
  have protectionR := protects (armSumBound true) fitsR
  have safeL := armSumExec P sL rfl rfl retL mappedL accessL
  have safeR := armSumRightSafe T args sR entry pre mappedR protectionR
  have lEq := A64.Exec.hw_final handler safeL (LinuxA64.loaded (armSumBound false) inputL left.toLayout)
    protectionL runL endL
  have relR := armRunOfHardware handler safeR (LinuxA64.loaded (armSumBound true) inputR right.toLayout)
    protectionR runR endR
  have rightEntry : A64.Rel.RelEntry (body armSumL) (body armSumR) sR :=
    ⟨entry.live,retR,entry.ret,entry.retAligned⟩
  have rEq := armSumRightValue rfl rightEntry mappedR accessR relR
  change xr l 0 = sumWords (A64.Rel.view sL.mem) srcL 0 count.toNat at lEq
  change xr r 0 = sumWords (A64.Rel.view sR.mem) srcR 0 count.toNat at rEq
  rw [lEq,rEq]
  exact sumWords_agree data


end

end NoCompiler.Deployment.Fixtures.Memory
