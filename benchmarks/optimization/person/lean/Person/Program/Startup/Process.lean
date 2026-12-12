import Person.Program.Startup.Evidence
import NoCompiler.Deployment.Linux.Brk

namespace Person.Program.Startup.Process
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.Linux

/-- The checked exact ELF prefix gives the number and argument of the
first request. In the stateful `brk` fragment that request has one response
for each VM state, and its observable trace and byte backing are framed.
This statement uses the previously checked hardware-only prefix. A lift
to a permission-aware process run still needs checked permissions on its
instruction fetches and data accesses. -/
theorem first_request (vm : NoCompiler.Deployment.Linux.Brk.VM) :
    ∃ s : NoCompiler.ISA.RV64.Mixed.State, Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top)
        (inP fullDom) Person.Program.Startup.Evidence.init s ∧
      Person.Program.Original.imgL.fetch s.integer.pc = some (.ordinary, 0x00000073) ∧
      s.integer.exit = none ∧
      ∃ e, NoCompiler.Deployment.Linux.Brk.Call vm s.integer (.returned vm e []) ∧
        (∀ out, NoCompiler.Deployment.Linux.Brk.Call vm s.integer out → out = .returned vm e []) ∧
        (returnState s.integer e []).pc = 0xd0a70#64 ∧
        (returnState s.integer e []).mem = s.integer.mem ∧
        (returnState s.integer e []).trace = s.integer.trace := by
  obtain ⟨s, path, fetch, live, pc, number, arg, _⟩ := Person.Program.Startup.Evidence.reaches_brk_query
  obtain ⟨e, call, effect⟩ := NoCompiler.Deployment.Linux.Brk.query_return (vm := vm) number arg
  refine ⟨s, path, fetch, live, e, call, ?_, ?_, ?_, ?_⟩
  · intro out other
    exact (NoCompiler.Deployment.Linux.Brk.query_unique number arg other).trans (NoCompiler.Deployment.Linux.Brk.query_unique number arg call).symm
  · rw [effect, sysRet_pc, pc]
    rfl
  · rw [effect, sysRet_mem]
  · rw [effect, sysRet_trace]

abbrev startupStep :=
  NoCompiler.Deployment.Linux.Step Person.Program.Original.imgL (fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm)
    (fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.canFetch) NoCompiler.Deployment.Linux.LPSStartup.Request

/-- The exact startup query is an actual transition of the stateful adapter
when the ecall instruction lies in its executable mapping. -/
theorem first_query_step {c : Config NoCompiler.Deployment.Linux.LPSStartup.OS}
    (pc : c.cpu.integer.pc = 0xd0a6c#64)
    (number : c.cpu.integer.reg Reg.a7 = 214#64) (arg : c.cpu.integer.reg Reg.a0 = 0)
    (live : c.cpu.integer.exit = none)
    (executable : c.os.vm.canFetch c.cpu.integer.pc .ordinary) :
    startupStep c (.next ⟨{c.cpu with integer := c.cpu.integer.sysRet c.os.vm.currentBrk}, c.os⟩) := by
  have fetch : Person.Program.Original.imgL.fetch c.cpu.integer.pc = some (.ordinary, 0x73) := by
    rw [Person.Program.Original.fetchL, pc]
    decide +kernel
  obtain ⟨e, call, effect⟩ := NoCompiler.Deployment.Linux.Brk.query_return (vm := c.os.vm) number arg
  have supported : NoCompiler.Deployment.Linux.LPSStartup.Request c.os c.cpu.integer (.returned c.os e []) := by
    cases osEq : c.os
    exact .brk (by simpa only [osEq] using call)
  have step := NoCompiler.Deployment.Linux.Step.syscall
    (perm := fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm)
    (canFetch := fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.canFetch) fetch executable live supported
  simpa only [applyOutcome, effect] using step

private theorem lift_startup {P : Perm} {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {u v : NoCompiler.ISA.RV64.Mixed.State}
    (data : P.le os.vm.perm) (text : os.vm.execRegions = Person.Program.Startup.Evidence.execRanges)
    (walk : Core.Steps (Person.Program.Startup.Evidence.StartupStepOn P) (inP fullDom) u v) :
    Core.Steps (Next startupStep) (fun x => x.cpu.integer.exit = none) ⟨u, os⟩ ⟨v, os⟩ := by
  induction walk with
  | refl => exact .refl _
  | @step before after finalState inside head _ ih =>
    obtain ⟨raw, i, fetched, exe, decoded, hw⟩ := head
    have executable : os.vm.canFetch before.integer.pc raw.1 := by
      unfold NoCompiler.Deployment.Linux.Brk.VM.canFetch
      rw [text]
      exact exe
    have supported : ∀ encoding, NoCompiler.ISA.RV64.Mixed.Operation.integer i ≠ .unmodeled encoding := by
      intro encoding same
      cases same
    exact .step inside.2 (.hardware fetched executable decoded supported (hw.mono data)) ih

/-- Lift the checked concrete startup into the stateful machine through its
first kernel response. The OS initially grants the checked LOAD and stack
permissions. This theorem is for the concrete startup layout, not all
Linux loader choices. -/
theorem checked_prefix_and_query (os : NoCompiler.Deployment.Linux.LPSStartup.OS)
    (data : Person.Program.Startup.Evidence.startupPerm.le os.vm.perm)
    (text : os.vm.execRegions = Person.Program.Startup.Evidence.execRanges) :
    ∃ c t : Config NoCompiler.Deployment.Linux.LPSStartup.OS,
      Core.Steps (Next startupStep) (fun x => x.cpu.integer.exit = none)
        ⟨Person.Program.Startup.Evidence.init, os⟩ c ∧
      startupStep c (.next t) ∧ c.os = os ∧ t.os = os ∧ t.cpu.integer.pc = 0xd0a70#64 := by
  obtain ⟨s, path, _, live, pc, number, arg⟩ := Person.Program.Startup.Evidence.reaches_brk_checked
  let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨s, os⟩
  let t : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨{s with integer := s.integer.sysRet os.vm.currentBrk}, os⟩
  have executable : os.vm.canFetch s.integer.pc .ordinary := by
    unfold NoCompiler.Deployment.Linux.Brk.VM.canFetch
    rw [text, pc]
    refine ⟨⟨0x83000, 0x5a000⟩, by decide +kernel, ?_⟩
    change (0xd0a6c#64 - 0x83000#64).toNat + 4 ≤ 0x5a000
    decide
  refine ⟨c, t, lift_startup data text path, first_query_step pc number arg live executable, rfl, rfl, ?_⟩
  change (s.integer.sysRet os.vm.currentBrk).pc = 0xd0a70#64
  rw [sysRet_pc, pc]
  rfl

/-- VM projection for the chosen startup image and stack. The initial break
and resource limit are inputs to the model, independent of integer registers. -/
def startupOS (initialBreak : Word) (limit : Nat) : NoCompiler.Deployment.Linux.LPSStartup.OS :=
  ⟨{ startBrk := initialBreak
     currentBrk := initialBreak
     initialSp := Person.Program.Startup.Evidence.layout.sp
     vmLimit := limit
     reserved := Person.Program.Startup.Evidence.startupPerm.rd ++ Person.Program.Startup.Evidence.startupPerm.wr
     liveGrants := []
     initialPerm := Person.Program.Startup.Evidence.startupPerm
     execRegions := Person.Program.Startup.Evidence.execRanges
     heapPages := [] }, none, none⟩

theorem concrete_prefix_and_query (initialBreak : Word) (limit : Nat) :
    ∃ c t : Config NoCompiler.Deployment.Linux.LPSStartup.OS,
      Core.Steps (Next startupStep) (fun x => x.cpu.integer.exit = none)
        ⟨Person.Program.Startup.Evidence.init, startupOS initialBreak limit⟩ c ∧
      startupStep c (.next t) ∧
      t.os = startupOS initialBreak limit ∧ t.cpu.integer.pc = 0xd0a70#64 := by
  obtain ⟨c, t, path, step, _, vm, pc⟩ :=
    checked_prefix_and_query (startupOS initialBreak limit) (Machine.Perm.le_refl _) rfl
  exact ⟨c, t, path, step, vm, pc⟩

private theorem followup_fetch :
    Person.Program.Original.imgL.fetch 0xd0a70 = some (.compressed, 0x87aa) ∧
    Person.Program.Original.imgL.fetch 0xd0a72 = some (.compressed, 0x9522) ∧
    Person.Program.Original.imgL.fetch 0xd0a74 = some (.ordinary, 0x73) := by
  rw [Person.Program.Original.fetchL]
  decide +kernel

private def followupCpu (s : NoCompiler.ISA.RV64.Mixed.State) : NoCompiler.ISA.RV64.Mixed.State :=
  {s with integer := ((s.integer.setReg 15 (s.integer.reg Reg.a0)).setReg Reg.a0
    (s.integer.reg Reg.a0 + s.integer.reg 8)).setPc 0xd0a74}

/-- The two exact instructions after the first return preserve a7 and make
the next request the returned break plus the startup allocation size in s0. -/
theorem next_request (P : Perm) {s : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = 0xd0a70#64) (live : s.integer.exit = none) :
    ∃ u t, Person.Program.Startup.Evidence.StartupStepOn P s u ∧
      Person.Program.Startup.Evidence.StartupStepOn P u t ∧ u.integer.exit = none ∧
      Person.Program.Original.imgL.fetch t.integer.pc = some (.ordinary, 0x73) ∧
      t.integer.pc = 0xd0a74#64 ∧ t.integer.exit = none ∧
      t.integer.reg Reg.a7 = s.integer.reg Reg.a7 ∧
      t.integer.reg Reg.a0 = s.integer.reg Reg.a0 + s.integer.reg 8 ∧ t = followupCpu s := by
  let u := {s with integer := (s.integer.setReg 15 (s.integer.reg Reg.a0)).setPc 0xd0a72}
  let t := {u with integer := (u.integer.setReg Reg.a0
    (s.integer.reg Reg.a0 + s.integer.reg 8)).setPc 0xd0a74}
  have f1 : Person.Program.Original.imgL.fetch s.integer.pc = some (.compressed, 0x87aa) := by
    rw [pc]
    exact followup_fetch.1
  have f2 : Person.Program.Original.imgL.fetch u.integer.pc = some (.compressed, 0x9522) := followup_fetch.2.1
  have uLive : u.integer.exit = none := by simpa [u] using live
  have uA0 : u.integer.reg Reg.a0 = s.integer.reg Reg.a0 := by
    simp [u, show Reg.a0 ≠ (15 : Reg) by decide]
  have uS0 : u.integer.reg 8 = s.integer.reg 8 := by
    simp [u, show (8 : Reg) ≠ 15 by decide]
  have first : NoCompiler.ISA.RV64.Mixed.exec .compressed (.integer (.rop .add 15 0 10)) s = some u := by
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, evalR, pc,
      State.reg_zero, show (10 : Reg) = Reg.a0 from rfl]
    rw [show (0 : Word) + s.integer.reg Reg.a0 = s.integer.reg Reg.a0 by bv_omega]
    rfl
  have second : NoCompiler.ISA.RV64.Mixed.exec .compressed (.integer (.rop .add 10 10 8)) u = some t := by
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, evalR,
      show (10 : Reg) = Reg.a0 from rfl, uA0, uS0]
    rfl
  have inText (address : Word)
      (covered : (address - 0x83000#64).toNat + 2 ≤ 0x5a000) :
      ∃ r ∈ Person.Program.Startup.Evidence.execRanges, r.covers address 2 := by
    exact ⟨⟨0x83000, 0x5a000⟩, by decide +kernel, covered⟩
  have checked0 : Person.Program.Startup.Evidence.StartupStepOn P s u := by
    refine ⟨(.compressed, 0x87aa), .rop .add 15 0 10, f1, ?_, rfl,
      .exec f1 rfl live trivial first⟩
    rw [pc]
    exact inText _ (by decide)
  have checked1 : Person.Program.Startup.Evidence.StartupStepOn P u t :=
    ⟨(.compressed, 0x9522), .rop .add 10 10 8, f2, inText 0xd0a72 (by decide), rfl,
      .exec f2 rfl uLive trivial second⟩
  refine ⟨u, t, checked0, checked1, uLive, followup_fetch.2.2, rfl, ?_, ?_, ?_, ?_⟩
  · simpa [t] using uLive
  · simp [t, u, show Reg.a7 ≠ Reg.a0 by decide, show Reg.a7 ≠ (15 : Reg) by decide]
  · simp [t, State.reg_setReg_same, show Reg.a0 ≠ 0 by decide]
  · rfl

/-- Concrete high-stack VM witness. Both images' LOAD pages are below the
chosen initial break, and the startup's first growth fits the budget. -/
def highOS : NoCompiler.Deployment.Linux.LPSStartup.OS :=
  let P := Person.Program.Startup.Evidence.layoutPerm Person.Program.Startup.Evidence.highLayout
  ⟨{ startBrk := 0x110000
     currentBrk := 0x110000
     initialSp := Person.Program.Startup.Evidence.highLayout.sp
     vmLimit := 0x1000000
     reserved := ⟨0x10e000, 0x1000⟩ :: (P.rd ++ P.wr)
     liveGrants := []
     initialPerm := P
     execRegions := Person.Program.Startup.Evidence.execRanges
     heapPages := [] }, none, none⟩

private theorem second_request_fits : NoCompiler.Deployment.Linux.Brk.CanGrow highOS.vm 0x110b10 := by
  constructor
  · decide +kernel
  · intro _
    refine ⟨by decide, ?_⟩
    change ∀ r ∈ ([⟨0x10e000, 0x1000⟩, ⟨0x10000, 0x73000⟩,
      ⟨0x83000, 0x5a000⟩, ⟨0x7fffffef0000, 0x20000⟩,
      ⟨0xdd000, 0x6000⟩, ⟨0xe3000, 0x2a000⟩] : List Region),
      ¬ ((0x110000 : Nat) < r.base.toNat + r.size ∧ r.base.toNat < 0x112000)
    simp only [List.forall_mem_cons, List.forall_mem_nil]
    decide +kernel

/-- For this checked layout the second brk request is reached in the
stateful model. Both admissible outcomes are exhibited: refusal preserves
the break, and successful growth advances it by the exact requested size. -/
theorem high_reaches_second_request :
    ∃ c : Config NoCompiler.Deployment.Linux.LPSStartup.OS,
      Core.Steps (Next startupStep) (fun x => x.cpu.integer.exit = none)
        ⟨Person.Program.Startup.Evidence.highInit, highOS⟩ c ∧
      c.cpu.integer.pc = 0xd0a74#64 ∧ c.cpu.integer.reg Reg.a0 = 0x110b10#64 ∧
      (∀ n, ¬ NoCompiler.Deployment.Linux.LPSStartup.Request c.os c.cpu.integer (.unsupported n)) ∧
      (∃ d, startupStep c (.next d) ∧ d.os.vm.currentBrk = 0x110000#64) ∧
      (∃ d, startupStep c (.next d) ∧ d.os.vm.currentBrk = 0x110b10#64 ∧
        d.cpu = Person.Program.Startup.Evidence.highAfterGrowth ∧
        d.os = {highOS with vm := NoCompiler.Deployment.Linux.Brk.grant highOS.vm 0x110b10}) := by
  obtain ⟨s, path, _, live, pc, number, arg, amount, firstExact⟩ :=
    Person.Program.Startup.Evidence.high_reaches_brk_checked
  let afterQuery := {s with integer := s.integer.sysRet highOS.vm.currentBrk}
  have executable : highOS.vm.canFetch s.integer.pc .ordinary := by
    unfold NoCompiler.Deployment.Linux.Brk.VM.canFetch
    rw [pc]
    refine ⟨⟨0x83000, 0x5a000⟩, by decide +kernel, ?_⟩
    change (0xd0a6c#64 - 0x83000#64).toNat + 4 ≤ 0x5a000
    decide
  have query : startupStep ⟨s, highOS⟩ (.next ⟨afterQuery, highOS⟩) :=
    first_query_step pc number arg live executable
  have nextPc : afterQuery.integer.pc = 0xd0a70#64 := by
    change (s.integer.sysRet _).pc = _
    rw [sysRet_pc, pc]
    rfl
  have nextLive : afterQuery.integer.exit = none := by simpa [afterQuery] using live
  obtain ⟨u, t, first, second, uLive, fetch, callPc, tLive, tNumber, tArg, exactCpu⟩ :=
    next_request (Person.Program.Startup.Evidence.layoutPerm Person.Program.Startup.Evidence.highLayout) nextPc nextLive
  have facts : t.integer.reg Reg.a7 = 214#64 ∧ t.integer.reg Reg.a0 = 0x110b10#64 := by
    constructor
    · rw [tNumber]
      simpa [afterQuery, State.sysRet, show Reg.a7 ≠ Reg.a0 by decide] using number
    · rw [tArg]
      simp only [afterQuery, State.sysRet, State.setPc_reg,
        State.reg_setReg_same _ _ _ (by decide : Reg.a0 ≠ 0),
        State.reg_setReg_other _ _ _ _ (by decide : (8 : Reg) ≠ Reg.a0), amount]
      rfl
  have suffix : Core.Steps
      (Person.Program.Startup.Evidence.StartupStepOn (Person.Program.Startup.Evidence.layoutPerm Person.Program.Startup.Evidence.highLayout))
      (inP fullDom) afterQuery t :=
    .step ⟨fullDom_mem _, nextLive⟩ first (.step ⟨fullDom_mem _, uLive⟩ second (.refl _))
  have all := (lift_startup (os := highOS) (Machine.Perm.le_refl _) rfl path).trans
    (.step live query (lift_startup (os := highOS) (Machine.Perm.le_refl _) rfl suffix))
  have executable2 : highOS.vm.canFetch t.integer.pc .ordinary := by
    unfold NoCompiler.Deployment.Linux.Brk.VM.canFetch
    rw [callPc]
    refine ⟨⟨0x83000, 0x5a000⟩, by decide +kernel, ?_⟩
    change (0xd0a74#64 - 0x83000#64).toNat + 4 ≤ 0x5a000
    decide
  have nonzero : t.integer.reg Reg.a0 ≠ 0 := by rw [facts.2]; decide
  have lower : highOS.vm.startBrk ≤ t.integer.reg Reg.a0 := by rw [facts.2]; decide
  have old : highOS.vm.currentBrk ≠ 0 := by decide
  have ordered : highOS.vm.currentBrk < t.integer.reg Reg.a0 := by rw [facts.2]; decide
  have allowed : NoCompiler.Deployment.Linux.Brk.CanGrow highOS.vm (t.integer.reg Reg.a0) := facts.2.symm ▸ second_request_fits
  have keep {os' e events} (request : NoCompiler.Deployment.Linux.LPSStartup.Request highOS t.integer (.returned os' e events)) :
      ∃ d, startupStep ⟨t, highOS⟩ (.next d) ∧ d.os = os' ∧
        d.cpu = {t with integer := returnState t.integer e events} := by
    let d : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨{t with integer := returnState t.integer e events}, os'⟩
    have transition := NoCompiler.Deployment.Linux.Step.syscall
      (perm := fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm)
      (canFetch := fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.canFetch)
      (c := (⟨t, highOS⟩ : Config NoCompiler.Deployment.Linux.LPSStartup.OS))
      (out := .returned os' e events) fetch executable2 tLive request
    exact ⟨d, transition, rfl, rfl⟩
  have refuse := keep (NoCompiler.Deployment.Linux.LPSStartup.Request.brk (os := highOS)
    (.unchanged facts.1 nonzero lower old (by bv_omega)))
  have advance := keep (NoCompiler.Deployment.Linux.LPSStartup.Request.brk (os := highOS)
    (.grow facts.1 nonzero lower old ordered allowed))
  obtain ⟨d, refusal, oldOS, _⟩ := refuse
  obtain ⟨e, growth, newOS, newCpu⟩ := advance
  have covered := NoCompiler.Deployment.Linux.LPSStartup.brk_dispatch_supported (os := highOS) facts.1
    (.inr ⟨old, by bv_omega⟩)
  refine ⟨⟨t, highOS⟩, all, callPc, facts.2, covered, ⟨d, refusal, ?_⟩, ⟨e, growth, ?_, ?_, ?_⟩⟩
  · rw [oldOS]
    rfl
  · rw [newOS]
    exact facts.2
  · have secondExact : t = Person.Program.Startup.Evidence.secondBrkFrom s := by
      rw [exactCpu]
      unfold followupCpu Person.Program.Startup.Evidence.secondBrkFrom
      have a0 : afterQuery.integer.reg Reg.a0 = 0x110000#64 := by
        simp [afterQuery, State.sysRet, highOS, show Reg.a0 ≠ 0 by decide]
      have r8 : afterQuery.integer.reg 8 = 0xb10#64 := by
        simpa [afterQuery, State.sysRet, show (8 : Reg) ≠ Reg.a0 by decide] using amount
      rw [a0, r8]
      rfl
    rw [facts.2, secondExact, firstExact] at newCpu
    exact newCpu
  · rw [facts.2] at newOS
    exact newOS

/-- The single-hart, no-device-memory startup profile, following the historical
LPS port of theories/Riscv/Sem.v at f1006fe8. The full I/O and
memory fence orders observations by other harts and devices. This profile
has neither, so the exact FENCE instruction changes only the PC. Other
unsupported instructions still have no hardware rule. -/
inductive SequentialStep : Config NoCompiler.Deployment.Linux.LPSStartup.OS → Result NoCompiler.Deployment.Linux.LPSStartup.OS → Prop where
  | ordinary {s out} : startupStep s out → SequentialStep s out
  | fence {s : Config NoCompiler.Deployment.Linux.LPSStartup.OS}
      (word : Person.Program.Original.imgL.fetch s.cpu.integer.pc = some (.ordinary, 0x0ff0000f))
      (executable : s.os.vm.canFetch s.cpu.integer.pc .ordinary)
      (live : s.cpu.integer.exit = none) :
      SequentialStep s (.next {s with cpu := Person.Program.Startup.Evidence.afterFence s.cpu})

/-- Without the sequential extension the base adapter has no successor at
this exact executable word. Its ordinary decoder classifies it as unmodeled. -/
theorem fence_needs_extension {c : Config NoCompiler.Deployment.Linux.LPSStartup.OS} {out : Result NoCompiler.Deployment.Linux.LPSStartup.OS}
    (word : Person.Program.Original.imgL.fetch c.cpu.integer.pc = some (.ordinary, 0x0ff0000f)) :
    ¬ startupStep c out := by
  intro step
  cases step with
  | hardware fetched _ decoded supported _ =>
    have raw := Option.some.inj (fetched.symm.trans word)
    subst raw
    have known : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x0ff0000f) =
        some (.unmodeled (.ordinary, 0x0ff0000f)) := rfl
    exact supported _ (Option.some.inj (decoded.symm.trans known))
  | syscall fetch _ _ _ =>
    have different := Option.some.inj (fetch.symm.trans word)
    exact (by decide : (0x73 : BitVec 32) ≠ 0x0ff0000f) (congrArg Prod.snd different)

private theorem lift_sequential {u v : Config NoCompiler.Deployment.Linux.LPSStartup.OS}
    (path : Core.Steps (Next startupStep) (fun x => x.cpu.integer.exit = none) u v) :
    Core.Steps (Next SequentialStep) (fun x => x.cpu.integer.exit = none) u v := by
  induction path with
  | refl => exact .refl _
  | step inside first _ ih => exact .step inside (.ordinary first) ih

/-- The successful growth branch reaches set_tid_address and executes its
stateful response in the single-hart startup profile. This is one branch;
the second brk refusal remains an admitted execution. -/
theorem high_reaches_tid :
    ∃ c d : Config NoCompiler.Deployment.Linux.LPSStartup.OS,
      Core.Steps (Next SequentialStep) (fun x => x.cpu.integer.exit = none)
        ⟨Person.Program.Startup.Evidence.highInit, highOS⟩ c ∧
      c.cpu.integer.pc = 0xcffea#64 ∧ c.cpu.integer.reg Reg.a7 = 96#64 ∧
      SequentialStep c (.next d) ∧ d.os.tid = some (d.cpu.integer.reg Reg.a0) := by
  obtain ⟨atBrk, startPath, _, _, _, _, growth, growStep, _, growCpu, growOS⟩ :=
    high_reaches_second_request
  let grownOS := {highOS with vm := NoCompiler.Deployment.Linux.Brk.grant highOS.vm 0x110b10}
  obtain ⟨f, through, fenceFetch, fenceLive, fencePc, fenceCpu⟩ :=
    Person.Program.Startup.Evidence.high_growth_reaches_fence
  obtain ⟨t, after, tidFetch, tidLive, tidPc, tidNumber⟩ :=
    Person.Program.Startup.Evidence.high_fence_to_tid
  have data : Person.Program.Startup.Evidence.highGrowthPerm.le grownOS.vm.perm := by
    simp only [Person.Program.Startup.Evidence.highGrowthPerm, grownOS, highOS,
      NoCompiler.Deployment.Linux.Brk.grant, NoCompiler.Deployment.Linux.Brk.VM.perm, List.append_nil]
    exact Machine.Perm.le_refl _
  have text : grownOS.vm.execRegions = Person.Program.Startup.Evidence.execRanges := rfl
  have toFence := lift_startup data text through
  have afterFence := lift_startup data text after
  have fetchable {pc : Word} (covers : (pc - 0x83000#64).toNat + 4 ≤ 0x5a000) :
      grownOS.vm.canFetch pc .ordinary :=
    ⟨⟨0x83000, 0x5a000⟩, by decide +kernel, covers⟩
  have fenceExe : grownOS.vm.canFetch f.integer.pc .ordinary := by
    rw [fencePc]
    exact fetchable (by decide)
  have nextFence : Next SequentialStep ⟨f, grownOS⟩
      ⟨Person.Program.Startup.Evidence.afterFence Person.Program.Startup.Evidence.highFence, grownOS⟩ := by
    have step : Next SequentialStep ⟨f, grownOS⟩ ⟨Person.Program.Startup.Evidence.afterFence f, grownOS⟩ :=
      .fence fenceFetch fenceExe fenceLive
    simpa only [fenceCpu] using step
  have sourceLive {out : Result NoCompiler.Deployment.Linux.LPSStartup.OS} (step : startupStep atBrk out) :
      atBrk.cpu.integer.exit = none := by
    cases step with
    | hardware _ _ _ _ hw =>
      cases hw with
      | exec _ _ live _ _ => exact live
    | syscall _ _ live _ => exact live
  have brkLive := sourceLive growStep
  have liftGrowth := (lift_sequential startPath).trans
    (.step brkLive (.ordinary growStep) (.refl _))
  have grown : growth = ⟨Person.Program.Startup.Evidence.highAfterGrowth, grownOS⟩ := by
    cases growth with
    | mk cpu os =>
      change cpu = Person.Program.Startup.Evidence.highAfterGrowth at growCpu
      change os = grownOS at growOS
      cases growCpu
      cases growOS
      rfl
  rw [grown] at liftGrowth
  have reached := liftGrowth.trans ((lift_sequential toFence).trans
    (.step fenceLive nextFence (lift_sequential afterFence)))
  obtain ⟨os', e, request, effect, tid⟩ :=
    NoCompiler.Deployment.Linux.LPSStartup.set_tid_address_supported (os := grownOS) tidNumber
  let d : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨{t with integer := returnState t.integer e []}, os'⟩
  have exe : grownOS.vm.canFetch t.integer.pc .ordinary := by
    rw [tidPc]
    exact fetchable (by decide)
  have syscall := NoCompiler.Deployment.Linux.Step.syscall
    (perm := fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm)
    (canFetch := fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.canFetch)
    (c := (⟨t, grownOS⟩ : Config NoCompiler.Deployment.Linux.LPSStartup.OS)) (out := .returned os' e [])
    tidFetch exe tidLive request
  refine ⟨⟨t, grownOS⟩, d, reached, tidPc, tidNumber, .ordinary syscall, ?_⟩
  change os'.tid = some ((returnState t.integer e []).reg Reg.a0)
  rw [effect, State.sysRet, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  exact tid

/-- The original ELF's RELRO helper selects PROT_READ and the mprotect
wrapper loads syscall 226. This checks the call site and wrapper bytes;
global reachability of that branch needs the loader/data invariant. -/
theorem relro_request_words :
    Person.Program.Original.imgL.fetch 0xd7db4 = some (.compressed, 0x4605) ∧
    NoCompiler.ISA.RV64.Mixed.decodeFetched (.compressed, 0x4605) = some (.integer (.iop .addi 12 0 1)) ∧
    Person.Program.Original.imgL.fetch 0xd7db6 = some (.compressed, 0x8d89) ∧
    NoCompiler.ISA.RV64.Mixed.decodeFetched (.compressed, 0x8d89) = some (.integer (.rop .sub 11 11 10)) ∧
    Person.Program.Original.imgL.fetch 0xd7db8 = some (.ordinary, 0xc38f50ef) ∧
    NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0xc38f50ef) = some (.integer (.jal 1 0x1f5438)) ∧
    Person.Program.Original.imgL.fetch 0xcd1f0 = some (.ordinary, 0x0e200893) ∧
    NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x0e200893) = some (.integer (.iop .addi 17 0 226)) ∧
    Person.Program.Original.imgL.fetch 0xcd1f4 = some (.ordinary, 0x73) := by
  rw [Person.Program.Original.fetchL]
  decide +kernel

#print axioms first_request
#print axioms next_request
#print axioms first_query_step
#print axioms relro_request_words
#print axioms checked_prefix_and_query
#print axioms concrete_prefix_and_query
#print axioms high_reaches_second_request
#print axioms high_reaches_tid
#print axioms fence_needs_extension
end Person.Program.Startup.Process
