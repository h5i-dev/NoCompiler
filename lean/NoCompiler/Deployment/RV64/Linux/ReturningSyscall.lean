import NoCompiler.Deployment.RV64.InPlace
import NoCompiler.ISA.RV64.Model.Lemmas
open NoCompiler.ISA.RV64

/-! State effects of a returning, non-I/O syscall. The caller supplies the
addresses where the call may change bytes. A footprint does not describe
page mappings, permissions, allocation, or the syscall result. Those effects
need syscall-specific semantics. Unclassified syscalls retain the existing
mixed-machine semantics. -/
namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv)

/-- A returning syscall resumes at pc + 4, sets a0, and preserves all other
integer state and bytes outside the write footprint. A call with an I/O event
or process exit uses its own transition relation. -/
def ReturnEffect (writes : Word → Prop) (s t : State) : Prop :=
  (∃ result, t = (s.sysRet result).setMem t.mem) ∧
    ∀ address, ¬ writes address → t.mem address = s.mem address

theorem ReturnEffect.pc {writes : Word → Prop} {s t : State}
    (effect : ReturnEffect writes s t) : t.pc = s.pc + 4 := by
  obtain ⟨⟨result, eq⟩, _⟩ := effect
  rw [eq]
  rfl

theorem ReturnEffect.reg {writes : Word → Prop} {s t : State}
    (effect : ReturnEffect writes s t) {r : Reg} (other : r ≠ Reg.a0) :
    t.reg r = s.reg r := by
  obtain ⟨⟨result, eq⟩, _⟩ := effect
  calc
    t.reg r = ((s.sysRet result).setMem t.mem : State).reg r := congrArg (·.reg r) eq
    _ = s.reg r := by
      rw [NoCompiler.ISA.RV64.State.setMem_reg, State.sysRet, NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_other _ _ _ _ other]

theorem returnEffect_empty {s t : State} :
    ReturnEffect (fun _ => False) s t ↔ ∃ result, t = s.sysRet result := by
  constructor
  · rintro ⟨⟨result, eq⟩, frame⟩
    have same : t.mem = s.mem := funext fun a => frame a not_false
    refine ⟨result, eq.trans ?_⟩
    rw [same, ← sysRet_mem s result]
    cases s.sysRet result
    rfl
  · rintro ⟨result, rfl⟩
    exact ⟨⟨result, rfl⟩, fun _ _ => rfl⟩

/-- A state-effect contract may classify only a subset of the environment's
calls. Other syscall behavior is governed by the surrounding model. -/
def EnvReturnEffect (E : SysEnv) (request : State → Prop)
    (writes : State → Word → Prop) : Prop :=
  ∀ s, request s → ReturnEffect (writes s) s (E.next s)

theorem returning_syscall_step {E : SysEnv} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {request : State → Prop} {writes : State → Word → Prop} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (contract : EnvReturnEffect E request writes) (call : request s.integer)
    (fetch : img.fetch s.integer.pc = some (.ordinary, 0x00000073))
    (step : stepM E img s t) :
    ReturnEffect (writes s.integer) s.integer t.integer ∧
      t = {s with integer := t.integer} := by
  rcases step with machine | ⟨_, _, rfl⟩
  · exact (machine.notSyscall fetch).elim
  · exact ⟨contract _ call, rfl⟩

#print axioms ReturnEffect.reg
#print axioms returnEffect_empty
#print axioms returning_syscall_step

end NoCompiler.Deployment.RV64
