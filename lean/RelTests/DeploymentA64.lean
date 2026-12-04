import RelTests.DeploymentFixtures
import NoCompiler.Deployment.LinuxA64
import NoCompiler.Deployment.AArch64
import NoCompiler.A64.Sound.Call
import NoCompiler.A64.Sound.Load

namespace NoCompiler.Deployment.Fixtures.Arm
open Arm64 NoCompiler.A64 NoCompiler.Deployment.AArch64

private def binary (extra : Bool) : Elf := if extra then armRight else armLeft
private def code (extra : Bool) : Code := if extra then armRightCode else armLeftCode
private def domain (extra : Bool) : Dom := [((code extra).base,4*(code extra).words.size)]
private def sysLoadPc (extra : Bool) : Word := (code extra).base + if extra then 8 else 4
private def grant (_ : Linux.Input) (s : Arm64.State) : NoCompiler.Perm := ⟨[⟨s.sp,8⟩],[]⟩
private def post (a : Linux.Input) (s t : Arm64.State) : Prop :=
  t.status = .Exited (BitVec.ofNat 64 a.argv.length) ∧ t.trace = [] ∧ t.mem = s.mem ∧ t.fs = s.fs

private theorem imageOK (extra : Bool) : codeCheck (binary extra) (code extra) = true := by
  cases extra
  · exact armLeftOk
  · exact armRightOk

set_option maxRecDepth 32000 in
private theorem ready (extra : Bool) :
    Ready (LinuxA64.target testPolicy (binary extra)) (code extra) grant :=
  (LinuxA64.ready (by cases extra <;> rfl) (imageOK extra)
    (fun _ _ legal => Linux.argcGrantFits legal)).2

private theorem advance {c : Code} {P : NoCompiler.Perm} {D : Dom} {s t : Arm64.State} {i : Arm64.Instr}
    (inD : D.mem s.pc) (live : s.status = .Running) (fetch : instrAt c s.pc = some i)
    (ok : A64.InstrOk P i s) (effect : A64.exec i s = t) (next : t.status = .Running) :
    A64.Reach c P D (· = t) s := by
  rw [← effect] at next ⊢
  exact Core.Reach.one ⟨inD,live⟩ ⟨_,.exec live fetch ok next⟩
    (fun _ h => step_det fetch ok h)

private theorem exitOnly {c : Code} {P : NoCompiler.Perm} {D : Dom} {s : Arm64.State}
    (inside : D.mem s.pc) (live : s.status = .Running)
    (fetch : instrAt c s.pc = some (.system false 0#16))
    (num : xr s 8 = 93) (tr : s.trace = []) :
    A64.Exec c P D (fun t => t.status = .Exited (xr s 0) ∧ t.trace = [] ∧
      t.mem = s.mem ∧ t.fs = s.fs) s := by
  let call : SysCall := {num := 93,exits := true}
  have member : call ∈ sysEnv.calls := by simp [sysEnv, linux, linuxCalls, call]
  have ok : sysEnv.Ok P s := ⟨call,member,num,by simp [SysCall.Ok,SysCall.inBuf,call]⟩
  let t := s.setStatus (.Exited (xr s 0))
  have exit : sysEnv.step s t := ⟨call,member,num,rfl⟩
  refine .step ⟨inside,live⟩ ⟨t,.svc live fetch ok exit⟩ ?_
  intro result st
  cases st with
  | exec _ h _ _ =>
    rw [fetch] at h
    cases h
    contradiction
  | ext _ h _ _ =>
    have none := extAt_none_of_instrAt fetch
    rw [none] at h
    cases h
  | svc _ _ _ allowed =>
    obtain ⟨which,whereAt,n,r⟩ := sysEnv.sound _ _ allowed
    simp only [sysEnv,linux,linuxCalls,List.mem_cons,List.not_mem_nil,or_false] at whereAt
    rcases whereAt with z|z|z|z <;> rw [z,num] at n <;> rw [z] at r
    · contradiction
    · contradiction
    · change result = s.setStatus (.Exited (xr s 0)) at r
      subst result
      exact .done ⟨(fun h => by cases h.2),rfl,tr,rfl,rfl⟩
    · contradiction

private theorem body (extra : Bool) :
    (LinuxA64.target testPolicy (binary extra)).Covers (fun a s => A64.Exec
      (code extra) (grant a s) (domain extra) (post a s) s) := by
  intro a w legal
  let s := LinuxA64.initial (binary extra) a w
  let n := BitVec.ofNat 64 a.argv.length
  let t := (s.writeReg64 (.gpr 0#5) n).advancePC
  let u := (if extra then t.writeReg64 (.gpr 0#5) n else t).setPC (sysLoadPc extra)
  let v := (u.writeReg64 (.gpr 8#5) 93).advancePC
  have entry : s.pc = (code extra).base := by
    change (binary extra).entry = (code extra).base
    cases extra <;> decide +kernel
  have live : s.status = .Running := rfl
  have read : s.mem.read64 s.sp = n := LinuxA64.argc legal.2
  have sAligned : Arm64.checkAddrSPAligned s (.Offset .sp 0#64) = true := by
    have h := legal.2.spAligned
    change (w.sp &&& 15#64 == 0#64) = true
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    exact h
  let loadOp : Arm64.Instr := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 0#64)
  have acc : (grant a s).canRead (s.sp+0#64) 8 := by
    rw [BitVec.add_zero]
    apply NoCompiler.Perm.canRead_of_covers (r := ⟨s.sp,8⟩)
    · simp [grant]
    · simp [Region.covers]
  have mapped : Mapped (grant a s) s.mem := (ready extra).mapped a w legal
  have valid : s.mem.canRead (s.sp+0#64) 8 = true :=
    canRead_of_bytes _ _ _ (fun i hi => mapped.1 _ (acc i hi))
  have effect : A64.exec loadOp s = t := by
    rw [exec_ldr_eq (s := s) (w := .W64) (sz := .X64) (signed := false)
      (rt := .gpr 0#5) (addr := .Offset .sp 0#64) sAligned valid]
    change (s.writeReg64 (.gpr 0#5) (s.mem.read64 (s.sp+0#64))).advancePC = t
    rw [BitVec.add_zero,read]
  have d0 : (domain extra).mem (code extra).base := by cases extra <;> decide
  have f0 : instrAt (code extra) (code extra).base = some loadOp := by cases extra <;> decide
  have r0 := advance (P := grant a s) (i := loadOp) (entry.symm ▸ d0) live (entry.symm ▸ f0) acc effect live
  have tpc : t.pc = (code extra).base+4 := congrArg (·+4) entry
  have r1 : A64.Reach (code extra) (grant a s) (domain extra) (· = u) t := by
    cases h : extra
    · have eq : t = u := by
        simp only [u,h]
        have pc : t.pc = sysLoadPc false := by simpa [h,sysLoadPc] using tpc
        exact (show t.setPC t.pc = t from rfl).symm.trans (congrArg t.setPC pc)
      exact .done eq
    · have d : (domain true).mem ((code extra).base+4) := by rw [h]; decide
      let addOp : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0#12 false
      have fetch : instrAt (code true) ((code extra).base+4) = some addOp := by rw [h]; decide
      have eff : A64.exec addOp t = u := by
        have pc : t.pc+4#64 = sysLoadPc true := by rw [tpc,h]; decide
        change (t.writeReg64 (.gpr 0#5) (AddWithCarry64 n 0 false).1).advancePC = _
        rw [awc_add]
        change (t.writeReg64 (.gpr 0#5) (n+0#64)).advancePC = _
        rw [BitVec.add_zero]
        simp only [Arm64.State.advancePC,Arm64.State.writeReg64,u,h, ↓reduceIte,Arm64.State.setPC]
        rw [pc]
      exact advance (i := addOp) (tpc.symm ▸ d) live (tpc.symm ▸ fetch) trivial eff (by simp [u,h,t,Arm64.State.setPC,Arm64.State.advancePC,Arm64.State.writeReg64,live])
  have d2 : (domain extra).mem (sysLoadPc extra) := by cases extra <;> decide
  have f2 : instrAt (code extra) (sysLoadPc extra) = some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) := by cases extra <;> decide
  have ulive : u.status = .Running := by cases h : extra <;> simp [u,h,t,Arm64.State.setPC,Arm64.State.advancePC,Arm64.State.writeReg64,live]
  have r2 : A64.Reach (code extra) (grant a s) (domain extra) (· = v) u :=
    advance (s := u) d2 ulive f2 trivial rfl ulive
  have d3 : (domain extra).mem (sysLoadPc extra+4) := by cases extra <;> decide
  have f3 : instrAt (code extra) (sysLoadPc extra+4) = some (.system false 0#16) := by cases extra <;> decide
  have xv : xr v 0 = n := by cases h : extra <;> simp [xr,v,u,t,h,
    Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.State.setPC,RegFile.read,RegFile.write]
  have trace : v.trace = [] := by cases h : extra <;> simp [v,u,t,h,Arm64.State.setPC,Arm64.State.advancePC,Arm64.State.writeReg64,s,LinuxA64.initial]
  have r3 := exitOnly (P := grant a s) (s := v) d3 ulive f3 rfl trace
  have mem : v.mem = s.mem := by cases h : extra <;> simp [v,u,t,h,Arm64.State.setPC,Arm64.State.advancePC,Arm64.State.writeReg64]
  have fs : v.fs = s.fs := by cases h : extra <;> simp [v,u,t,h,Arm64.State.setPC,Arm64.State.advancePC,Arm64.State.writeReg64]
  rw [xv] at r3
  have finalRun : A64.Exec (code extra) (grant a s) (domain extra) (post a s) v :=
    Core.Exec.mono (fun _ ⟨ret,events,bytes,files⟩ => ⟨ret,events,bytes.trans mem,files.trans fs⟩) r3
  exact r0.trans fun _ e => e.symm ▸ r1.trans fun _ e => e.symm ▸ r2.trans fun _ e => e.symm ▸ finalRun

/-- Apply the existing machine theorem directly to the ELF-derived state. -/
theorem whole (extra : Bool) (a : Linux.Input) (w : LinuxA64.Choice)
    (legal : (LinuxA64.target testPolicy (binary extra)).legal a w) (h : A64.Adequacy.HandlerOk svc) :
    let s := LinuxA64.initial (binary extra) a w
    ∀ t, A64.HwRun svc (domain extra) s t → ¬ InD (domain extra) t → post a s t := by
  intro s t run final
  have bound := ready extra
  exact A64.Exec.hw_final h (body extra a w legal) (bound.loaded a w legal)
    (bound.protectedCode a w legal) run final

private theorem finishedRun {c : Code} {P : NoCompiler.Perm} {D : Dom}
    {Q : Arm64.State → Prop} {s : Arm64.State}
    (handler : A64.Adequacy.HandlerOk svc) (h : A64.Exec c P D Q s)
    (loaded : c.LoadedA s.mem) (protectedCode : Protected c P) :
    ∃ t, A64.HwRun svc D s t ∧ ¬ InD D t := by
  induction h with
  | done hq => exact ⟨_, .refl, hq.1⟩
  | step inside next _ ih =>
    obtain ⟨u, step⟩ := next
    obtain ⟨v, hardware⟩ := Adequacy.step_toHw svc loaded step
    have allowed := Adequacy.hwStep_toStep handler loaded step hardware
    obtain ⟨t, run, final⟩ := ih v allowed (Adequacy.step_loaded allowed protectedCode loaded)
    exact ⟨t, .step inside hardware run, final⟩

theorem finishes (extra : Bool) (input : Linux.Input) (choice : LinuxA64.Choice)
    (legal : (LinuxA64.target testPolicy (binary extra)).legal input choice)
    (handler : A64.Adequacy.HandlerOk svc) :
    ∃ t, A64.HwRun svc (domain extra) (LinuxA64.initial (binary extra) input choice) t ∧
      ¬ InD (domain extra) t :=
  let bound := ready extra
  finishedRun handler (body extra input choice legal) (bound.loaded input choice legal)
    (bound.protectedCode input choice legal)

/-- Compare the process exit observations under the checked SVC contract,
    with independent ELF, stack, and random bytes on each side. -/
theorem independentExit (leftInput rightInput : Linux.Input)
    (same : leftInput.SameInvocation rightInput)
    (left : LinuxA64.Choice) (right : LinuxA64.Choice)
    (leftLegal : (LinuxA64.target testPolicy armLeft).legal leftInput left)
    (rightLegal : (LinuxA64.target testPolicy armRight).legal rightInput right)
    (handler : A64.Adequacy.HandlerOk svc) {l r : Arm64.State}
    (runL : A64.HwRun svc (domain false) (LinuxA64.initial armLeft leftInput left) l)
    (runR : A64.HwRun svc (domain true) (LinuxA64.initial armRight rightInput right) r)
    (endL : ¬ InD (domain false) l) (endR : ¬ InD (domain true) r) :
    l.status = r.status ∧ l.trace = r.trace := by
  obtain ⟨exitL, traceL, _, _⟩ := whole false leftInput left leftLegal handler l runL endL
  obtain ⟨exitR, traceR, _, _⟩ := whole true rightInput right rightLegal handler r runR endR
  exact ⟨by rw [exitL, exitR, same.1], traceL.trans traceR.symm⟩

set_option maxRecDepth 32000 in
example (handler : A64.Adequacy.HandlerOk svc) :
    let left : LinuxA64.Choice := ⟨lowerStack armLeft, {}⟩
    let right : LinuxA64.Choice := ⟨upperStack armRight, {}⟩
    let inputR := { sample with randomBytes := 99 }
    ∃ l r,
      A64.HwRun svc (domain false) (LinuxA64.initial armLeft sample left) l ∧
      A64.HwRun svc (domain true) (LinuxA64.initial armRight inputR right) r ∧
      (¬ InD (domain false) l) ∧ (¬ InD (domain true) r) ∧
      l.status = r.status ∧ l.trace = r.trace := by
  intro left right inputR
  have legalL : (LinuxA64.target testPolicy armLeft).legal sample left :=
    ⟨rfl, armLeftLegal⟩
  have legalR : (LinuxA64.target testPolicy armRight).legal inputR right :=
    ⟨rfl, armRightLegal.withRandomBytes 99⟩
  obtain ⟨l, runL, endL⟩ := finishes false sample left legalL handler
  obtain ⟨r, runR, endR⟩ := finishes true inputR right legalR handler
  exact ⟨l, r, runL, runR, endL, endR,
    independentExit sample inputR ⟨rfl,rfl⟩ left right legalL legalR handler runL runR endL endR⟩

end NoCompiler.Deployment.Fixtures.Arm
