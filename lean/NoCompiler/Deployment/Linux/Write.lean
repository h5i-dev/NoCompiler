import NoCompiler.Deployment.Linux.Process
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux
open NoCompiler.Rel

/-- The sequential Linux write fragment, with explicit VM readability on
successful transfers. Error replies do not read the user buffer. -/
inductive WriteCall {OS : Type} (permissions : OS → Perm)
    (os : OS) (s : State) : Outcome OS → Prop where
  | ok (count : Nat) (number : s.reg Reg.a7 = sysWrite)
      (bound : count ≤ (s.reg Reg.a2).toNat) (limit : count ≤ maxRW)
      (progress : 0 < (s.reg Reg.a2).toNat → 0 < count)
      (readable : count = 0 ∨ (permissions os).canRead (s.reg Reg.a1) count) :
      WriteCall permissions os s
        (.returned os ⟨BitVec.ofNat 64 count, [], [], [], []⟩
          [.write (s.reg Reg.a0 &&& 0xffffffff#64) (readBytes s.mem (s.reg Reg.a1) count)])
  | error (errno : Nat) (number : s.reg Reg.a7 = sysWrite)
      (positive : 1 ≤ errno) (valid : errno ≤ 4095) :
      WriteCall permissions os s
        (.returned os ⟨-(BitVec.ofNat 64 errno), [], [], [], []⟩ [])

/-- Dispatch write requests before consulting the underlying process model. -/
def withWrite {OS : Type} (permissions : OS → Perm)
    (base : OS → State → Outcome OS → Prop)
    (os : OS) (s : State) (out : Outcome OS) : Prop :=
  WriteCall permissions os s out ∨ (s.reg Reg.a7 ≠ sysWrite ∧ base os s out)

theorem withWrite_covered {OS : Type} {permissions : OS → Perm}
    {base : OS → State → Outcome OS → Prop} {os : OS} {s : State}
    (number : s.reg Reg.a7 = sysWrite) :
    (∃ out, withWrite permissions base os s out) ∧
      ∀ n, ¬ withWrite permissions base os s (.unsupported n) := by
  refine ⟨⟨_, .inl (.error 14 number (by decide) (by decide))⟩, ?_⟩
  intro n reply
  rcases reply with write | ⟨other, _⟩
  · cases write
  · exact other number

end NoCompiler.Deployment.Linux
