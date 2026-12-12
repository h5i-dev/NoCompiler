import Person.Program.Runtime.TLS.Continuation

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

/-- Replay the instructions after a successful set_tid_address reply
until the next syscall. -/
noncomputable def robustWalk (candidate : Bool) (tid : Word) : Option NoCompiler.ISA.RV64.Mixed.State := do
  let s ← tidWalk candidate
  let os := {(afterGrowth candidate).os with tid := some tid}
  walk candidate os (.ordinary, 0x73) 80
    {s with integer := s.integer.sysRet tid}

private def robustArgs (s : NoCompiler.ISA.RV64.Mixed.State) : Word × Word × Word × Word :=
  (s.integer.reg Reg.a7, s.integer.reg Reg.a0, s.integer.reg 11, s.integer.pc)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
theorem robust_profile (candidate : Bool) :
    ∃ s, robustWalk candidate 1 = some s ∧
      robustArgs s = (99, breakBase candidate + 0xe0, 24, 0xd002a) := by
  have checked : (robustWalk candidate 1).map robustArgs =
      some (99, breakBase candidate + 0xe0, 24, 0xd002a) := by
    cases candidate <;> decide +kernel
  exact Option.map_eq_some_iff.mp checked

/-- The current resolver has no returning case for the robust-list
registration encountered by the replay. -/
theorem robust_reply_declined {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {s : State}
    {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS} (number : s.reg Reg.a7 = 99)
    (reply : withWrite (fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm)
      (NoCompiler.Deployment.Linux.AnonymousMmap.extend NoCompiler.Deployment.Linux.LPSStartup.Request) os s out) :
    out = .unsupported 99 := by
  rcases reply with write | ⟨_, map | ⟨_, base⟩⟩
  · cases write <;> simp_all [sysWrite]
  · cases map with
    | failure map | success map _ =>
      exact (by decide : (99 : Word) ≠ 222) (number.symm.trans map.1) |>.elim
  · cases base with
    | brk call => cases call <;> simp_all
    | brkUnsupported other _ | tidKnown other _ | tidAssigned other _ _ => simp_all
    | exit other => simp_all
    | unsupported => rw [number]

#print axioms robust_profile
#print axioms robust_reply_declined

end Person.Program.Linux.TLSBoot
