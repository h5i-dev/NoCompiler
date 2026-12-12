import Person.Program.Linux.LoadedWitness
open NoCompiler.ISA.RV64
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
set_option maxRecDepth 20000

namespace Person.Program.Linux

/-! Check the first allocation-sized growth on each side's actual boot
VM. The old heap is allowed to start below the candidate's added LOAD
because it belongs to the other process. -/
theorem loaded_growth_left : NoCompiler.Deployment.Linux.Brk.CanGrow (loadedWitness 0x1000000).osL.vm 0x10db10 := by
  constructor
  · decide +kernel
  · intro _
    refine ⟨by decide +kernel, ?_⟩
    change ∀ r ∈ ([⟨0x7fffffef0000, 0x20000⟩, ⟨0x10000, 0x73000⟩,
      ⟨0x83000, 0x5a000⟩, ⟨0xdd000, 0x6000⟩, ⟨0xe3000, 0x2a000⟩] : List Region),
      ¬ ((0x10d000 : Nat) < r.base.toNat + r.size ∧ r.base.toNat < 0x10f000)
    simp only [List.forall_mem_cons]
    decide +kernel
theorem loaded_growth_right : NoCompiler.Deployment.Linux.Brk.CanGrow (loadedWitness 0x1000000).osR.vm 0x10fb10 := by
  constructor
  · decide +kernel
  · intro _
    refine ⟨by decide +kernel, ?_⟩
    change ∀ r ∈ ([⟨0x7fffffef0000, 0x20000⟩, ⟨0x10000, 0x73000⟩,
      ⟨0x83000, 0x5a000⟩, ⟨0xdd000, 0x6000⟩, ⟨0xe3000, 0x2a000⟩, ⟨0x10e000, 0x1000⟩] : List Region),
      ¬ ((0x10f000 : Nat) < r.base.toNat + r.size ∧ r.base.toNat < 0x111000)
    simp only [List.forall_mem_cons]
    decide +kernel

/-- The model admits corresponding successful growth for the same request
size. The callers supply the observed request registers. This is an
admissibility result and does not assert a boot-to-request run. -/
theorem corresponding_growth {l r : State}
    (numberL : l.reg Reg.a7 = 214#64) (numberR : r.reg Reg.a7 = 214#64)
    (requestL : l.reg Reg.a0 = 0x10db10) (requestR : r.reg Reg.a0 = 0x10fb10) :
    let boot := loadedWitness 0x1000000
    ∃ osL osR eL eR, startupModel.admissible boot.osL l (.returned osL eL []) ∧
      startupModel.admissible boot.osR r (.returned osR eR []) ∧
      eL.result = 0x10db10 ∧ eR.result = 0x10fb10 ∧
      osL.vm.currentBrk = 0x10db10 ∧ osR.vm.currentBrk = 0x10fb10 := by
  dsimp only
  have growL : NoCompiler.Deployment.Linux.Brk.CanGrow (loadedWitness 0x1000000).osL.vm (l.reg Reg.a0) :=
    requestL.symm ▸ loaded_growth_left
  have growR : NoCompiler.Deployment.Linux.Brk.CanGrow (loadedWitness 0x1000000).osR.vm (r.reg Reg.a0) :=
    requestR.symm ▸ loaded_growth_right
  refine ⟨_, _, _, _, NoCompiler.Deployment.Linux.LPSStartup.Request.brk (.grow numberL ?_ ?_ ?_ ?_ growL),
    NoCompiler.Deployment.Linux.LPSStartup.Request.brk (.grow numberR ?_ ?_ ?_ ?_ growR), requestL, requestR, requestL, requestR⟩
  all_goals first | (rw [requestL]; decide +kernel) | (rw [requestR]; decide +kernel) | decide +kernel

end Person.Program.Linux
