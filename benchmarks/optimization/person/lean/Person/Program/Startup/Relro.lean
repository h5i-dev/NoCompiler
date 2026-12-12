import Person.Program.Startup.Process
import NoCompiler.Deployment.Linux.Protect

namespace Person.Program.Startup.Relro
set_option maxRecDepth 6000
open NoCompiler NoCompiler.Rel NoCompiler.Deployment NoCompiler.Deployment.Linux

private def pages (s : Segment) : Region :=
  let start := s.pageStart linux4K
  ⟨BitVec.ofNat 64 start, s.pageEnd linux4K - start⟩

def loadWrites : List Region := (Person.Program.Original.segs.filter Segment.writable).map pages

def relro : Region := ⟨0xdd000, 0x6000⟩

private theorem loadWrites_exact :
    loadWrites = [relro, ⟨0xe3000, 0x2a000⟩] := by decide +kernel

/-- The load mapping selected by the RELRO request is one complete writable
ELF mapping. Its neighboring writable LOAD is disjoint. A runtime VM
still needs to establish the same isolation from other mappings. -/
theorem elf_load_relro_shape : WholeMapping (⟨[], loadWrites⟩ : Perm) relro := by
  refine ⟨by rw [loadWrites_exact]; simp, ?_⟩
  intro q mem other a inside overlap
  change q ∈ loadWrites at mem
  rw [loadWrites_exact] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with same | rfl
  · exact other same
  · change (a - 0xdd000#64).toNat < 0x6000 at inside
    change (a - 0xe3000#64).toNat < 0x2a000 at overlap
    bv_omega

private theorem intStep {s t : NoCompiler.ISA.RV64.Mixed.State} {width : NoCompiler.ISA.RV64.Mixed.Width}
    {word : BitVec 32} {i : Instr}
    (fetch : Person.Program.Original.imgL.fetch s.integer.pc = some (width, word))
    (decode : NoCompiler.ISA.RV64.Mixed.decodeFetched (width, word) = some (.integer i))
    (live : s.integer.exit = none) (ordinary : i ≠ .ecall)
    (effect : NoCompiler.ISA.RV64.Mixed.exec width (.integer i) s = some t) :
    NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top s t :=
  .exec fetch decode live (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top i s.integer ordinary) effect

/-- Starting on the taken RELRO branch with the page-aligned range already
computed, the ELF executes the actual four instructions that request protection.
The premises about the branch and range are local, not startup reachability. -/
theorem relro_setup {s : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = 0xd7db4#64) (live : s.integer.exit = none)
    (lo : s.integer.reg 10 = 0xdd000#64) (hi : s.integer.reg 11 = 0xe3000#64) :
    ∃ t, Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top)
      (NoCompiler.Deployment.RV64.inP NoCompiler.Deployment.RV64.fullDom) s t ∧
      t.integer.pc = 0xcd1f4#64 ∧ t.integer.exit = none ∧
      t.integer.reg Reg.a7 = 226#64 ∧ t.integer.reg Reg.a0 = 0xdd000#64 ∧
      t.integer.reg Reg.a1 = 0x6000#64 ∧ t.integer.reg Reg.a2 = 1#64 := by
  obtain ⟨f0, d0, f1, d1, f2, d2, f3, d3, _⟩ := Person.Program.Startup.Process.relro_request_words
  let u := {s with integer := (s.integer.setReg 12 1).setPc 0xd7db6}
  let v := {u with integer := (u.integer.setReg 11 0x6000).setPc 0xd7db8}
  let w := {v with integer := (v.integer.setReg 1 0xd7dbc).setPc 0xcd1f0}
  let t := {w with integer := (w.integer.setReg 17 226).setPc 0xcd1f4}
  have e0 : NoCompiler.ISA.RV64.Mixed.exec .compressed (.integer (.iop .addi 12 0 1)) s = some u := by
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, evalI, State.reg_zero, pc]
    rfl
  have uLo : u.integer.reg 10 = 0xdd000#64 := by
    simpa [u, show (10 : Reg) ≠ 12 by decide] using lo
  have uHi : u.integer.reg 11 = 0xe3000#64 := by
    simpa [u, show (11 : Reg) ≠ 12 by decide] using hi
  have e1 : NoCompiler.ISA.RV64.Mixed.exec .compressed (.integer (.rop .sub 11 11 10)) u = some v := by
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, evalR, uLo, uHi]
    rfl
  have e2 : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer (.jal 1 0x1f5438)) v = some w := by
    have vpc : v.integer.pc = 0xd7db8#64 := rfl
    have width : NoCompiler.ISA.RV64.Mixed.Width.ordinary.bytes = 4#64 := rfl
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, vpc, width]
    rfl
  have e3 : NoCompiler.ISA.RV64.Mixed.exec .ordinary (.integer (.iop .addi 17 0 226)) w = some t := by
    have wpc : w.integer.pc = 0xcd1f0#64 := rfl
    simp only [NoCompiler.ISA.RV64.Mixed.exec, NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, evalI, State.reg_zero, wpc]
    rfl
  have hu : u.integer.exit = none := by simpa [u] using live
  have hv : v.integer.exit = none := by simpa [v] using hu
  have hw : w.integer.exit = none := by simpa [w] using hv
  have f0' : Person.Program.Original.imgL.fetch s.integer.pc = some (.compressed, 0x4605) := by
    exact (congrArg Person.Program.Original.imgL.fetch pc).trans f0
  have step0 := intStep f0' d0 live (by decide) e0
  have step1 := intStep (s := u) (t := v) f1 d1 hu (by decide) e1
  have step2 := intStep (s := v) (t := w) f2 d2 hv (by decide) e2
  have step3 := intStep (s := w) (t := t) f3 d3 hw (by decide) e3
  refine ⟨t, .step ⟨NoCompiler.Deployment.RV64.fullDom_mem _, live⟩ step0
    (.step ⟨NoCompiler.Deployment.RV64.fullDom_mem _, hu⟩ step1
      (.step ⟨NoCompiler.Deployment.RV64.fullDom_mem _, hv⟩ step2
        (.step ⟨NoCompiler.Deployment.RV64.fullDom_mem _, hw⟩ step3 (.refl _)))), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [t] using hw
  · simp [t, Reg.a7, State.reg_setReg_same]
  · simpa [t, w, v, Reg.a0, show (10 : Reg) ≠ 17 by decide,
      show (10 : Reg) ≠ 1 by decide, show (10 : Reg) ≠ 11 by decide] using uLo
  · simp [t, w, v, Reg.a1, State.reg_setReg_same,
      show (11 : Reg) ≠ 17 by decide, show (11 : Reg) ≠ 1 by decide]
  · simp [t, w, v, u, Reg.a2, State.reg_setReg_same, show (12 : Reg) ≠ 17 by decide,
      show (12 : Reg) ≠ 1 by decide, show (12 : Reg) ≠ 11 by decide]

abbrev processStep (provider : NoCompiler.Deployment.Linux.LPSStartup.OS → State → Region → ProtectReply → Prop) :=
  Step Person.Program.Original.imgL (fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm)
    (fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.canFetch) (WithReadOnly provider)

/-- At the real ecall, the checked runtime mapping and a kernel response
select an explicit stateful transition. No register/memory rewrite from the
old unrestricted model is involved. -/
theorem relro_process_step {provider} {c : Config NoCompiler.Deployment.Linux.LPSStartup.OS} {response : ProtectReply}
    (pc : c.cpu.integer.pc = 0xcd1f4#64) (live : c.cpu.integer.exit = none)
    (executable : c.os.vm.canFetch c.cpu.integer.pc .ordinary)
    (request : ReadOnlyRequest c.os.vm c.cpu.integer relro)
    (selected : provider c.os c.cpu.integer relro response) :
    processStep provider c (applyOutcome c (applyProtectReply c.os relro response)) := by
  have fetch := (congrArg Person.Program.Original.imgL.fetch pc).trans
    Person.Program.Startup.Process.relro_request_words.2.2.2.2.2.2.2.2
  exact .syscall fetch executable live (.protect request selected)

#print axioms elf_load_relro_shape
#print axioms relro_setup
#print axioms relro_process_step
end Person.Program.Startup.Relro
