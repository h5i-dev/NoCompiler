import Person.Program.Startup.Evidence
import NoCompiler.Deployment.RV64.Sys
import NoCompiler.Deployment.RV64.Linux.ReturningSyscall

/-! A returning zero-address Linux brk query preserves the user state except
for its result and continuation. Heap growth and mapping state are outside
this query model. -/
namespace Person.Program.Runtime.Allocator.BrkQuery
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv)

def IsQuery (s : State) : Prop := s.reg Reg.a7 = 214#64 ∧ s.reg Reg.a0 = 0#64

instance (s : State) : Decidable (IsQuery s) :=
  inferInstanceAs (Decidable (_ ∧ _))

def QueryPreserving (E : SysEnv) : Prop :=
  EnvReturnEffect E IsQuery (fun _ _ => False)

theorem no_sys_answer {s t : State} (query : IsQuery s) : ¬ Sys s t := by
  intro step
  have number := query.1
  rcases sys_a7 step with h | h | h | h <;>
    simp_all [sysWrite, sysRead, sysExit, sysExitGroup]

/-- A fixed break value witnesses compatibility with the existing Sys contract.
The fallback is the existing write environment. -/
def queryEnv (currentBreak : Word) : SysEnv where
  next s := if IsQuery s then s.sysRet currentBreak else writeEnv.next s
  valid s hasAnswer := by
    by_cases query : IsQuery s
    · obtain ⟨t, step⟩ := hasAnswer
      exact (no_sys_answer query step).elim
    · rw [if_neg query]
      exact writeEnv.valid s hasAnswer

theorem queryEnv_preserving (currentBreak : Word) :
    QueryPreserving (queryEnv currentBreak) := by
  intro s query
  exact returnEffect_empty.mpr ⟨currentBreak, if_pos query⟩

theorem query_step {E : SysEnv} {img : NoCompiler.ISA.RV64.Mixed.Image} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (preserves : QueryPreserving E) (query : IsQuery s.integer)
    (fetch : img.fetch s.integer.pc = some (.ordinary, 0x00000073))
    (step : stepM E img s t) :
    ∃ result, t = {s with integer := s.integer.sysRet result} := by
  obtain ⟨effect, shape⟩ := returning_syscall_step preserves query fetch step
  obtain ⟨result, answer⟩ := returnEffect_empty.mp effect
  exact ⟨result, by simpa only [answer] using shape⟩

theorem query_step_pc {E : SysEnv} {img : NoCompiler.ISA.RV64.Mixed.Image} {s t : NoCompiler.ISA.RV64.Mixed.State}
    (preserves : QueryPreserving E) (query : IsQuery s.integer)
    (fetch : img.fetch s.integer.pc = some (.ordinary, 0x00000073))
    (step : stepM E img s t) :
    t.integer.pc = s.integer.pc + 4 := by
  obtain ⟨result, rfl⟩ := query_step preserves query fetch step
  rfl

/-- The checked hardware prefix reaches the query under every environment.
The query contract then forces the original ELF to resume at 0xd0a70. -/
theorem startup_query_resume {E : SysEnv} (preserves : QueryPreserving E) :
    ∃ s t, ReachedM E Person.Program.Original.imgL fullDom Person.Program.Startup.Evidence.init s ∧
      stepM E Person.Program.Original.imgL s t ∧ t.integer.pc = 0xd0a70#64 ∧
      ∃ result, t = {s with integer := s.integer.sysRet result} := by
  obtain ⟨s, path, fetch, live, pc, number, arg, _⟩ :=
    Person.Program.Startup.Evidence.reaches_brk_query
  have lift {u v} (walk : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top)
      (inP fullDom) u v) : Core.Steps (stepM E Person.Program.Original.imgL) (inP fullDom) u v := by
    induction walk with
    | refl => exact .refl _
    | step inside hw _ ih => exact .step inside (stepM_of_step hw) ih
  let t := {s with integer := E.next s.integer}
  have step : stepM E Person.Program.Original.imgL s t := .inr ⟨fetch, live, rfl⟩
  have query : IsQuery s.integer := ⟨number, arg⟩
  exact ⟨s, t, lift path, step, by rw [query_step_pc preserves query fetch step, pc]; rfl,
    query_step preserves query fetch step⟩

#print axioms queryEnv_preserving
#print axioms query_step
#print axioms startup_query_resume
end Person.Program.Runtime.Allocator.BrkQuery
