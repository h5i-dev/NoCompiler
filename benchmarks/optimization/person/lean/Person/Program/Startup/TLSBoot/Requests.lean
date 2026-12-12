import Person.Program.Startup.TLSBoot.Replay
open NoCompiler.ISA.RV64

namespace Person.Program.Linux.TLSBoot

open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Deployment.RV64
open NoCompiler.Deployment.RV64.Elf NoCompiler.Deployment.Linux

set_option Elab.async false
set_option maxRecDepth 100000

def breakBase : Bool → Word
  | false => 0x10d000
  | true => 0x10f000

def requestAddress (candidate : Bool) : Word := breakBase candidate + 0xb10

theorem initialBreak (candidate : Bool) :
    (initial candidate).os.vm.currentBrk = breakBase candidate ∧
      (initial candidate).os.vm.startBrk = breakBase candidate := by
  cases candidate <;> decide +kernel

noncomputable def firstRequest (candidate : Bool) :=
  walk candidate (initial candidate).os (.ordinary, 0x73) 625 (startCpu candidate)

noncomputable def firstCpu (candidate : Bool) :=
  (firstRequest candidate).getD (startCpu candidate)

def firstRegisters (s : NoCompiler.ISA.RV64.Mixed.State) : Word × Word × Word × Word :=
  (s.integer.pc, s.integer.reg Reg.a7, s.integer.reg Reg.a0, s.integer.reg 8)

def firstValues : Word × Word × Word × Word := (0xd0a6c, 214, 0, 0xb10)

theorem firstPrefix {candidate : Bool} {choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    (checked : (firstRequest candidate).map firstRegisters = some firstValues) :
    let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨firstCpu candidate, (initial candidate).os⟩
    Core.Steps (Execution.step (machine startupModel (image candidate) choose))
      Execution.running (.current (initial candidate)) (.current c) ∧
      (image candidate).fetch c.cpu.integer.pc = some (.ordinary, 0x73) ∧
      c.cpu.integer.exit = none ∧ firstRegisters c.cpu = firstValues := by
  obtain ⟨s, done, facts⟩ := Option.map_eq_some_iff.mp checked
  have cpu : firstCpu candidate = s := by simp [firstCpu, done]
  obtain ⟨path, fetch, live⟩ := walk_sound (choose := choose) 625 done
  dsimp only
  rw [cpu]
  refine ⟨?_, fetch, live, facts⟩
  rw [startCpu_eq] at path
  exact path

def queryReply (os : NoCompiler.Deployment.Linux.LPSStartup.OS) : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS :=
  .returned os ⟨os.vm.currentBrk, [], [], [], []⟩ []

def grantReply (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (result : Word) : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS :=
  .returned {os with vm := NoCompiler.Deployment.Linux.Brk.grant os.vm result}
    ⟨result, [], NoCompiler.Deployment.Linux.Brk.growPages os.vm.currentBrk result, [], []⟩ []

noncomputable def queryCpu (candidate : Bool) : NoCompiler.ISA.RV64.Mixed.State :=
  let s := firstCpu candidate
  { s with integer := s.integer.sysRet (breakBase candidate) }

noncomputable def secondCpu (candidate : Bool) : NoCompiler.ISA.RV64.Mixed.State :=
  let s := queryCpu candidate
  { s with integer :=
    ((s.integer.setReg 15 (breakBase candidate)).setReg Reg.a0 (requestAddress candidate)).setPc 0xd0a74 }

theorem queryAdmitted {candidate : Bool}
    (checked : (firstRequest candidate).map firstRegisters = some firstValues) :
    startupModel.admissible (initial candidate).os (firstCpu candidate).integer
      (queryReply (initial candidate).os) := by
  have facts := (firstPrefix (choose := fun _ _ => .fault) checked).2.2.2
  exact .brk (.query (congrArg (·.2.1) facts) (.inl (congrArg (·.2.2.1) facts)))

theorem queryForces {candidate : Bool} {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (checked : (firstRequest candidate).map firstRegisters = some firstValues)
    (admitted : startupModel.admissible (initial candidate).os (firstCpu candidate).integer out) :
    out = queryReply (initial candidate).os := by
  have facts := (firstPrefix (choose := fun _ _ => .fault) checked).2.2.2
  have number : (firstCpu candidate).integer.reg Reg.a7 = 214 := congrArg (·.2.1) facts
  have arg : (firstCpu candidate).integer.reg Reg.a0 = 0 := congrArg (·.2.2.1) facts
  cases admitted with
  | brk call =>
    have forced := NoCompiler.Deployment.Linux.Brk.query_unique number arg call
    cases forced
    rfl
  | brkUnsupported _ call => cases NoCompiler.Deployment.Linux.Brk.query_unique number arg call
  | tidKnown other _ | tidAssigned other _ _ =>
    rw [number] at other
    contradiction
  | exit other => rw [number] at other; rcases other with h | h <;> contradiction
  | unsupported others => exact (others.1 number).elim

theorem executable {candidate : Bool} {pc : Word} {w : NoCompiler.ISA.RV64.Mixed.Width}
    (safe : (pc - 0x83000#64).toNat + w.bytes.toNat ≤ 0x5a000) :
    (initial candidate).os.vm.canFetch pc w := by
  have member : ⟨0x83000, 0x5a000⟩ ∈ (initial candidate).os.vm.execRegions := by
    cases candidate <;> decide +kernel
  exact ⟨_, member, safe⟩

theorem toSecond {candidate : Bool} {choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    (checked : (firstRequest candidate).map firstRegisters = some firstValues)
    (choice : choose (initial candidate).os (firstCpu candidate).integer =
      queryReply (initial candidate).os) :
    let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨secondCpu candidate, (initial candidate).os⟩
    Core.Steps (Execution.step (machine startupModel (image candidate) choose))
      Execution.running (.current (initial candidate)) (.current c) ∧
      (image candidate).fetch c.cpu.integer.pc = some (.ordinary, 0x73) ∧
      c.cpu.integer.exit = none ∧ c.cpu.integer.reg Reg.a7 = 214 ∧
      c.cpu.integer.reg Reg.a0 = requestAddress candidate := by
  obtain ⟨path, fetch, live, facts⟩ := firstPrefix (choose := choose) checked
  let s := firstCpu candidate
  let q := queryCpu candidate
  let a : NoCompiler.ISA.RV64.Mixed.State :=
    {q with integer := (q.integer.setReg 15 (breakBase candidate)).setPc 0xd0a72}
  let t := secondCpu candidate
  let os := (initial candidate).os
  let m := machine startupModel (image candidate) choose
  have sPc : s.integer.pc = 0xd0a6c := congrArg Prod.fst facts
  have number : s.integer.reg Reg.a7 = 214 := congrArg (·.2.1) facts
  have size : s.integer.reg 8 = 0xb10 := congrArg (·.2.2.2) facts
  have mapQuery : os.vm.canFetch s.integer.pc .ordinary := by
    apply executable
    rw [sPc]
    decide
  have query : m ⟨s, os⟩ (.next ⟨q, os⟩) := by
    have h := Step.syscall (img := image candidate) (perm := startupModel.permissions)
      (canFetch := startupModel.executable) (syscall := Resolved startupModel.admissible choose)
      (c := ⟨s, os⟩) (out := queryReply os) fetch mapQuery live
      ⟨choice.symm, queryAdmitted checked⟩
    have ret : returnState s.integer ⟨os.vm.currentBrk, [], [], [], []⟩ [] = q.integer := by
      simp only [returnState, Effects.apply, List.foldl_nil, List.append_nil, q, queryCpu]
      rw [(initialBreak candidate).1]
      rfl
    simpa only [queryReply, applyOutcome, ret, q, queryCpu, s, m, machine] using h
  have qPc : q.integer.pc = 0xd0a70 := by
    change (s.integer.sysRet _).pc = _
    rw [sysRet_pc, sPc]
    rfl
  have qA0 : q.integer.reg Reg.a0 = breakBase candidate := by
    simp only [q, queryCpu, State.sysRet, NoCompiler.ISA.RV64.State.setPc_reg,
      NoCompiler.ISA.RV64.State.reg_setReg_same _ _ _ (by decide : Reg.a0 ≠ 0)]
  have qSize : q.integer.reg 8 = 0xb10 := by
    simpa only [q, queryCpu, State.sysRet, NoCompiler.ISA.RV64.State.setPc_reg,
      NoCompiler.ISA.RV64.State.reg_setReg_other _ _ _ _ (by decide : (8 : Reg) ≠ Reg.a0)] using size
  have qLive : q.integer.exit = none := live
  have aLive : a.integer.exit = none := live
  have fetchQuery : (image candidate).fetch q.integer.pc = some (.compressed, 0x87aa) := by
    rw [qPc, exact_fetch]
    cases candidate <;> decide +kernel
  have fetchCalc : (image candidate).fetch a.integer.pc = some (.compressed, 0x9522) := by
    change (image candidate).fetch 0xd0a72 = _
    rw [exact_fetch]
    cases candidate <;> decide +kernel
  have fetchSecond : (image candidate).fetch t.integer.pc = some (.ordinary, 0x73) := by
    change (image candidate).fetch 0xd0a74 = _
    rw [exact_fetch]
    cases candidate <;> decide +kernel
  have prepEffect : NoCompiler.ISA.RV64.Mixed.exec .compressed (.integer (.rop .add 15 0 10)) q = some a := by
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, evalR, qPc,
      NoCompiler.ISA.RV64.State.reg_zero, show (10 : Reg) = Reg.a0 from rfl, qA0]
    rw [show (0 : Word) + breakBase candidate = breakBase candidate by bv_omega]
    rfl
  have addEffect : NoCompiler.ISA.RV64.Mixed.exec .compressed (.integer (.rop .add 10 10 8)) a = some t := by
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, evalR,
      show (10 : Reg) = Reg.a0 from rfl, a, NoCompiler.ISA.RV64.State.setPc_reg,
      NoCompiler.ISA.RV64.State.reg_setReg_other _ _ _ _ (by decide : Reg.a0 ≠ (15 : Reg)),
      NoCompiler.ISA.RV64.State.reg_setReg_other _ _ _ _ (by decide : (8 : Reg) ≠ 15), qA0, qSize]
    rfl
  have prep : m ⟨q, os⟩ (.next ⟨a, os⟩) :=
    .hardware fetchQuery (executable (by rw [qPc]; decide)) rfl (by intro _ bad; cases bad)
      (.exec fetchQuery rfl qLive trivial prepEffect)
  have advance : m ⟨a, os⟩ (.next ⟨t, os⟩) :=
    .hardware fetchCalc (executable (by change (0xd0a72#64 - 0x83000#64).toNat + 2 ≤ 0x5a000; decide)) rfl (by intro _ bad; cases bad)
      (.exec fetchCalc rfl aLive trivial addEffect)
  refine ⟨path.trans (.step live (.take live query)
    (.step qLive (.take qLive prep) (.step aLive (.take aLive advance) (.refl _)))),
    fetchSecond, live, ?_, ?_⟩
  · simpa only [t, secondCpu, queryCpu, State.sysRet, NoCompiler.ISA.RV64.State.setPc_reg,
      NoCompiler.ISA.RV64.State.reg_setReg_other _ _ _ _ (by decide : Reg.a7 ≠ Reg.a0),
      NoCompiler.ISA.RV64.State.reg_setReg_other _ _ _ _ (by decide : Reg.a7 ≠ (15 : Reg))] using number
  · simp only [secondCpu, NoCompiler.ISA.RV64.State.setPc_reg,
      NoCompiler.ISA.RV64.State.reg_setReg_same _ _ _ (by decide : Reg.a0 ≠ 0)]

end Person.Program.Linux.TLSBoot
