import NoCompiler.Deployment.RV64.Liveness.Dead
import NoCompiler.Deployment.RV64.ControlFlow.Sites
import NoCompiler.Deployment.RV64.Sys
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context

variable (E : SysEnv) (img : NoCompiler.ISA.RV64.Mixed.Image) (P : Dom) (s0 : NoCompiler.ISA.RV64.Mixed.State)

/-- The indirect hardware steps from outside the region land only at its entry. -/
def JumpEntryHyp (D : Dom) (e : Word) : Prop :=
  ∀ l l', ReachedM E img P s0 l → inP P l → ¬ D.mem l.integer.pc →
    NoCompiler.ISA.RV64.Mixed.Step img Perm.top l l' → Dynamic img l → AtEntry D e l'

/-- The indirect hardware steps from outside the region to its entry originate at listed sites. -/
def JumpCallHyp (D : Dom) (e : Word) (S : List Word) : Prop :=
  ∀ l l', ReachedM E img P s0 l → inP P l → ¬ D.mem l.integer.pc →
    NoCompiler.ISA.RV64.Mixed.Step img Perm.top l l' → Dynamic img l →
    live l' → l'.integer.pc = e → l.integer.pc ∈ S

variable {E img P s0}

/-- Inspect the instruction four bytes before each possible syscall return address. -/
theorem syscall_resume_outside {D : Dom} {foot : State → Word → Prop}
    {regs : State → List Reg} (hloc : EnvRegs E foot regs)
    (hscan : ∀ pc, D.mem pc → noEcall img.fetch (pc - 4) = true)
    {l l' : NoCompiler.ISA.RV64.Mixed.State}
    (hf : img.fetch l.integer.pc = some (.ordinary, 0x00000073))
    (ht : l' = {l with integer := E.next l.integer})
    (hl : live l') : ¬ D.mem l'.integer.pc := by
  subst l'
  have hp := hloc.2 l.integer hl
  change ¬ D.mem (E.next l.integer).pc
  rw [hp]
  intro hm
  have hs := hscan (l.integer.pc + 4) hm
  rw [BitVec.add_sub_cancel] at hs
  simp [noEcall, hf] at hs

theorem dynHyp_of_jump {D : Dom} {e : Word} {foot : State → Word → Prop}
    {regs : State → List Reg} (hloc : EnvRegs E foot regs)
    (hscan : ∀ pc, D.mem pc → noEcall img.fetch (pc - 4) = true)
    (hj : JumpEntryHyp E img P s0 D e) : DynHyp E img P s0 D e := by
  intro l l' hr hp ho hs hd
  rcases hs with hh | ⟨hf, _, ht⟩
  · exact hj l l' hr hp ho hh hd
  · exact fun hl hm => False.elim (syscall_resume_outside hloc hscan hf ht hl hm)

theorem callHyp_of_jump {D : Dom} {e : Word} {S : List Word} {foot : State → Word → Prop}
    {regs : State → List Reg} (hloc : EnvRegs E foot regs)
    (hscan : ∀ pc, D.mem pc → noEcall img.fetch (pc - 4) = true)
    (he : D.mem e) (hj : JumpCallHyp E img P s0 D e S) : CallHyp E img P s0 D e S := by
  intro l l' hr hp ho hs hl hentry hd
  rcases hs with hh | ⟨hf, _, ht⟩
  · exact hj l l' hr hp ho hh hd hl hentry
  · exact False.elim (syscall_resume_outside hloc hscan hf ht hl (hentry ▸ he))

end NoCompiler.Deployment.RV64
