import Person.Program.Linux.Launch
import NoCompiler.Deployment.Linux.Brk
open NoCompiler.ISA.RV64

/-! The extra LOAD affects the loader's program break. A boot relation
for the nonrandomized ET_EXEC profile cannot couple the first queries
by requiring identical return values. This does not decide the final
observable relation. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64

theorem distinct_boot_breaks {left right : NoCompiler.Deployment.Linux.Brk.VM}
    (loadL : left.currentBrk = BitVec.ofNat 64 (loadEndPage Person.ConvHot.elfO))
    (loadR : right.currentBrk = BitVec.ofNat 64 (loadEndPage Person.ConvHot.elfR)) :
    left.currentBrk ≠ right.currentBrk := by
  rw [loadL, loadR, initial_break_bases.1, initial_break_bases.2]
  decide

theorem query_replies_distinct {left right : NoCompiler.Deployment.Linux.Brk.VM} {l r : State} {eL eR : Effects}
    (loadL : left.currentBrk = BitVec.ofNat 64 (loadEndPage Person.ConvHot.elfO))
    (loadR : right.currentBrk = BitVec.ofNat 64 (loadEndPage Person.ConvHot.elfR))
    (numberL : l.reg Reg.a7 = 214) (numberR : r.reg Reg.a7 = 214)
    (zeroL : l.reg Reg.a0 = 0) (zeroR : r.reg Reg.a0 = 0)
    (responseL : NoCompiler.Deployment.Linux.Brk.Call left l (.returned left eL []))
    (responseR : NoCompiler.Deployment.Linux.Brk.Call right r (.returned right eR [])) :
    eL.result ≠ eR.result := by
  have value {vm : NoCompiler.Deployment.Linux.Brk.VM} {s : State} {e : Effects}
      (number : s.reg Reg.a7 = 214) (zero : s.reg Reg.a0 = 0)
      (response : NoCompiler.Deployment.Linux.Brk.Call vm s (.returned vm e [])) :
      e.result = vm.currentBrk := by
    have unique := NoCompiler.Deployment.Linux.Brk.query_unique number zero response
    exact congrArg (fun out => match out with
      | .returned _ effects _ => effects.result
      | _ => 0#64) unique
  rw [value numberL zeroL responseL, value numberR zeroR responseR]
  exact distinct_boot_breaks loadL loadR


/-- The unequal boot replies advance to the same instruction and preserve
the byte backing, but a0 is now a live value with different provenance.
The next startup path needs a relation that follows that difference. -/
theorem project_boot_queries {left right : NoCompiler.Deployment.Linux.Brk.VM} {l r : State}
    (loadL : left.currentBrk = BitVec.ofNat 64 (loadEndPage Person.ConvHot.elfO))
    (loadR : right.currentBrk = BitVec.ofNat 64 (loadEndPage Person.ConvHot.elfR))
    (cpu : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ (fun x => Person.Program.Replacement.OneShot.Elf.Zp x ∨ Person.Program.Replacement.OneShot.Elf.Zall x) l r)
    (numberL : l.reg Reg.a7 = 214) (numberR : r.reg Reg.a7 = 214)
    (zeroL : l.reg Reg.a0 = 0) (zeroR : r.reg Reg.a0 = 0) :
    ∃ eL eR, NoCompiler.Deployment.Linux.Brk.Call left l (.returned left eL []) ∧
      NoCompiler.Deployment.Linux.Brk.Call right r (.returned right eR []) ∧
      let a := returnState l eL []
      let b := returnState r eR []
      a.pc = b.pc ∧ a.trace = b.trace ∧ a.exit = b.exit ∧
      (∀ x, visible x → a.mem x = b.mem x) ∧
      (∀ q, q ≠ Reg.a0 → a.reg q = b.reg q) ∧
      a.reg Reg.a0 = left.currentBrk ∧ b.reg Reg.a0 = right.currentBrk ∧
      a.reg Reg.a0 ≠ b.reg Reg.a0 := by
  obtain ⟨eL, leftReply, projectionL⟩ := NoCompiler.Deployment.Linux.Brk.query_return (vm := left) numberL zeroL
  obtain ⟨eR, rightReply, projectionR⟩ := NoCompiler.Deployment.Linux.Brk.query_return (vm := right) numberR zeroR
  refine ⟨eL, eR, leftReply, rightReply, ?_⟩
  simp only [projectionL, projectionR, sysRet_pc, sysRet_trace, sysRet_exit, sysRet_mem]
  obtain ⟨_, pc, trace, exit, mem⟩ := agz_iff.mp cpu
  have result (s : State) (v : Word) : (s.sysRet v).reg Reg.a0 = v := by
    simp only [State.sysRet, NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_same _ _ _ (by decide : Reg.a0 ≠ 0)]
  have other (s : State) (v : Word) (q : Reg) (different : q ≠ Reg.a0) :
      (s.sysRet v).reg q = s.reg q := by
    simp only [State.sysRet, NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_other _ _ _ _ different]
  refine ⟨congrArg (· + 4#64) pc, trace, exit, ?_, ?_,
    result _ _, result _ _, ?_⟩
  · intro x visibleByte
    exact mem x (fun hit => hit.elim visibleByte.1 visibleByte.2)
  · intro q hq
    rw [other _ _ _ hq, other _ _ _ hq]
    exact cpu.reg (some q) rfl
  · rw [result, result]
    exact distinct_boot_breaks loadL loadR

end Person.Program.Linux
