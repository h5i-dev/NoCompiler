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
    Ready (LinuxA64.target (binary extra)) (code extra) grant :=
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
    (LinuxA64.target (binary extra)).Covers (fun a s => A64.Exec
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

theorem whole (extra : Bool) (a : Linux.Input) (w : LinuxA64.Choice)
    (legal : (LinuxA64.target (binary extra)).legal a w) (h : A64.Adequacy.HandlerOk svc) :
    let s := LinuxA64.initial (binary extra) a w
    Guarantees svc (code extra) (domain extra) (grant a s) s (post a s) :=
  fromExec (ready extra) h (body extra) a w legal

set_option maxRecDepth 32000 in
example (h : A64.Adequacy.HandlerOk svc) :
    ∃ t, A64.HwRun svc (domain false)
      (LinuxA64.initial armLeft sample ⟨lowerStack armLeft, {}⟩) t ∧
      t.status = .Exited (BitVec.ofNat 64 sample.argv.length) := by
  let choice : LinuxA64.Choice := ⟨lowerStack armLeft, {}⟩
  have legal : (LinuxA64.target armLeft).legal sample choice := ⟨rfl, armLeftLegal⟩
  let initial := LinuxA64.initial armLeft sample choice
  let handoff : Linux.Input → Arm64.State → Prop := fun a s => a = sample ∧ s = initial
  have represents : (LinuxA64.target armLeft).RepresentsHandoffs handoff := by
    intro a s entry
    rcases entry with ⟨rfl, rfl⟩
    exact ⟨choice, legal, rfl⟩
  have process := processAtHandoff (ready false) h represents sample (post sample)
    ⟨initial, rfl, rfl⟩ (by
      intro w allowed
      exact ⟨⟨by change (domain false).mem armLeft.entry; decide +kernel, rfl⟩,
        Core.Exec.mono (fun _ result => ⟨_, result.1, result⟩) (body false sample w allowed)⟩)
  obtain ⟨t, run, _, _, result⟩ := (process initial ⟨rfl, rfl⟩).2
  exact ⟨t, run, result.1⟩

theorem pair (a : Linux.Input) (hL : A64.Adequacy.HandlerOk svcL) (hR : A64.Adequacy.HandlerOk svcR) :
    Core.PartialEquiv (leftStep svcL) (fun p => InD (domain false) p.1)
      (rightStep svcR) (fun p => InD (domain true) p.2) id id
      (fun p => ∃ l r, (LinuxA64.target armLeft).legal a l ∧ (LinuxA64.target armRight).legal a r ∧
        p.1 = LinuxA64.initial armLeft a l ∧ p.2 = LinuxA64.initial armRight a r)
      (fun _ l r => l.1.status = r.2.status ∧ l.1.trace = r.2.trace) :=
  paired (LinuxA64.target armLeft) (LinuxA64.target armRight) (domain false) (domain true) a
    (fun s t => s.status = t.status ∧ s.trace = t.trace)
    (fun w legal t run final =>
      let h := (fromExec (ready false) hL (body false) a w legal).2.1 t run final
      show t.status = .Exited (BitVec.ofNat 64 a.argv.length) ∧ t.trace = [] from ⟨h.1,h.2.1⟩)
    (fun w legal t run final =>
      let h := (fromExec (ready true) hR (body true) a w legal).2.1 t run final
      show t.status = .Exited (BitVec.ofNat 64 a.argv.length) ∧ t.trace = [] from ⟨h.1,h.2.1⟩)
    (fun _ _ h k => ⟨h.1.trans k.1.symm,h.2.trans k.2.symm⟩)

set_option maxRecDepth 32000 in
/-- Regression over two linked ELF images and different stack placements.
The fixture handoff is deliberately a test of composition, not kernel adequacy. -/
example (h : A64.Adequacy.HandlerOk svc) :
    ∃ l r, A64.HwRun svc (domain false)
      (LinuxA64.initial armLeft sample ⟨lowerStack armLeft, {}⟩) l ∧
      A64.HwRun svc (domain true)
      (LinuxA64.initial armRight sample ⟨upperStack armRight, {}⟩) r ∧
      (l.status = .Exited 2) ∧ (r.status = .Exited 2) ∧ l.trace = r.trace := by
  let wl : LinuxA64.Choice := ⟨lowerStack armLeft, {}⟩
  let wr : LinuxA64.Choice := ⟨upperStack armRight, {}⟩
  let handoff (extra : Bool) (a : Linux.Input) (s : Arm64.State) : Prop :=
    ∃ w, (LinuxA64.target (binary extra)).legal a w ∧
      LinuxA64.initial (binary extra) a w = s
  have rep (extra : Bool) : (LinuxA64.target (binary extra)).RepresentsHandoffs (handoff extra) :=
    fun _ _ h => h
  have hL : handoff false sample (LinuxA64.initial (binary false) sample wl) :=
    ⟨wl, ⟨rfl, armLeftLegal⟩, rfl⟩
  have hR : handoff true sample (LinuxA64.initial (binary true) sample wr) :=
    ⟨wr, ⟨rfl, armRightLegal⟩, rfl⟩
  have checked (extra : Bool) : ∀ w, (LinuxA64.target (binary extra)).legal sample w →
      let s := LinuxA64.initial (binary extra) sample w
      InD (domain extra) s ∧ A64.Exec (code extra) (grant sample s) (domain extra)
        (fun t => ∃ status, t.status = .Exited status ∧ post sample s t) s := by
    intro w legal
    refine ⟨
      ⟨by change (domain extra).mem (binary extra).entry; cases extra <;> decide +kernel, rfl⟩,
      Core.Exec.mono (fun _ h => ⟨_, h.1, h⟩) (body extra sample w legal)⟩
  have proof := processPairAtHandoff h h (ready false) (ready true) (rep false) (rep true)
    sample ⟨_,hL⟩ ⟨_,hR⟩ (fun t => (t.status, t.trace)) (fun t => (t.status, t.trace)) (post sample) (post sample)
    (checked false) (checked true) (fun _ _ _ _ left right =>
      left.matchOfAgreement right (fun _ _ l r =>
        Prod.ext (l.1.trans r.1.symm) (l.2.1.trans r.2.1.symm))) _ _ hL hR
  obtain ⟨l, runL, normalL⟩ := proof.2.2.1
  have finalL : ¬ InD (domain false) l := by
    obtain ⟨status, hs⟩ := normalL
    intro inside
    simp [InD, hs] at inside
  have lEq := proof.1.2.1 l runL finalL
  obtain ⟨_, _, lPost⟩ := lEq
  obtain ⟨r, runR, _, rEq⟩ := (proof.2.2.2.2 (l.status,l.trace)).mp ⟨l, runL, normalL, rfl⟩
  exact ⟨l, r, runL, runR, lPost.1, (congrArg Prod.fst rEq).trans lPost.1, (congrArg Prod.snd rEq).symm⟩

end NoCompiler.Deployment.Fixtures.Arm
