import Person.Program.Linux.RandomProcess

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def allocatorAddress (candidate : Bool) : Word := breakBase candidate + 0x21b10

theorem allocator_growth_allowed (candidate : Bool) :
    NoCompiler.Deployment.Linux.Brk.CanGrow (afterGrowth candidate).os.vm (allocatorAddress candidate) := by
  cases candidate
  · constructor
    · decide +kernel
    · intro _
      refine ⟨by decide +kernel, ?_⟩
      change ∀ r ∈ ([⟨0x7fffffef0000, 0x20000⟩, ⟨0x10000, 0x73000⟩,
        ⟨0x83000, 0x5a000⟩, ⟨0xdd000, 0x6000⟩, ⟨0xe3000, 0x2a000⟩,
        ⟨0x10d000, 0xb10⟩] : List Region),
        ¬ ((0x10e000 : Nat) < r.base.toNat + r.size ∧ r.base.toNat < 0x130000)
      simp only [List.forall_mem_cons]
      decide +kernel
  · constructor
    · decide +kernel
    · intro _
      refine ⟨by decide +kernel, ?_⟩
      change ∀ r ∈ ([⟨0x7fffffef0000, 0x20000⟩, ⟨0x10000, 0x73000⟩,
        ⟨0x83000, 0x5a000⟩, ⟨0xdd000, 0x6000⟩, ⟨0xe3000, 0x2a000⟩,
        ⟨0x10e000, 0x1000⟩, ⟨0x10f000, 0xb10⟩] : List Region),
        ¬ ((0x110000 : Nat) < r.base.toNat + r.size ∧ r.base.toNat < 0x132000)
      simp only [List.forall_mem_cons]
      decide +kernel

/-- The second heap allocation grows the same rounded extent and moves
the break by the same relative amount on both ELF layouts. -/
theorem allocator_growth_pages (candidate : Bool) :
    NoCompiler.Deployment.Linux.Brk.growPages (afterGrowth candidate).os.vm.currentBrk (allocatorAddress candidate) =
      [⟨breakBase candidate + 4096, 0x21000⟩] := by
  cases candidate <;> rfl

/-- The normalized allocator response is either the requested growth
or the previous break. Both responses preserve the allocation decision
across the ELF layouts. -/
theorem allocator_growth_response {candidate : Bool} {s : State} {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (number : s.reg Reg.a7 = 214) (address : s.reg Reg.a0 = allocatorAddress candidate)
    (admitted : NoCompiler.Deployment.Linux.LPSStartup.Request (afterGrowth candidate).os s out) :
    out = grantReply (afterGrowth candidate).os (allocatorAddress candidate) ∨
    out = queryReply (afterGrowth candidate).os := by
  have nonzero : s.reg Reg.a0 ≠ 0 := by rw [address]; cases candidate <;> decide
  have minimum : ¬ s.reg Reg.a0 < (afterGrowth candidate).os.vm.startBrk := by
    rw [address]; cases candidate <;> decide +kernel
  have old : (afterGrowth candidate).os.vm.currentBrk ≠ 0 := by
    cases candidate <;> decide +kernel
  have order : (afterGrowth candidate).os.vm.currentBrk ≤ s.reg Reg.a0 := by
    rw [address]; cases candidate <;> decide +kernel
  cases admitted with
  | brk call =>
    cases call with
    | query _ q => exact (q.elim nonzero minimum).elim
    | unchanged => exact .inr rfl
    | grow =>
      rw [← address]
      exact .inl rfl
  | brkUnsupported n call =>
    exact (NoCompiler.Deployment.Linux.LPSStartup.brk_dispatch_supported number (.inr ⟨old, order⟩)
      _ (.brkUnsupported n call)).elim
  | tidKnown other _ | tidAssigned other _ _ =>
    exact ((by decide : (214 : Word) ≠ 96) (number.symm.trans other)).elim
  | exit other =>
    rcases other with left | right
    · exact ((by decide : (214 : Word) ≠ 93) (number.symm.trans left)).elim
    · exact ((by decide : (214 : Word) ≠ 94) (number.symm.trans right)).elim
  | unsupported other => exact (other.1 number).elim

theorem allocator_growth_choice (candidate grow : Bool) {s : State}
    (number : s.reg Reg.a7 = 214) (address : s.reg Reg.a0 = allocatorAddress candidate) :
    NoCompiler.Deployment.Linux.LPSStartup.Request (afterGrowth candidate).os s
      (if grow then grantReply (afterGrowth candidate).os (allocatorAddress candidate)
       else queryReply (afterGrowth candidate).os) := by
  have nonzero : s.reg Reg.a0 ≠ 0 := by rw [address]; cases candidate <;> decide
  have min : (afterGrowth candidate).os.vm.startBrk ≤ s.reg Reg.a0 := by
    rw [address]; cases candidate <;> decide +kernel
  have old : (afterGrowth candidate).os.vm.currentBrk ≠ 0 := by
    cases candidate <;> decide +kernel
  have order : (afterGrowth candidate).os.vm.currentBrk < s.reg Reg.a0 := by
    rw [address]; cases candidate <;> decide +kernel
  cases grow
  · exact .brk (.unchanged number nonzero min old (BitVec.le_of_lt order))
  · have can : NoCompiler.Deployment.Linux.Brk.CanGrow (afterGrowth candidate).os.vm (s.reg Reg.a0) :=
      address.symm ▸ allocator_growth_allowed candidate
    change NoCompiler.Deployment.Linux.LPSStartup.Request _ _ (grantReply _ (allocatorAddress candidate))
    rw [← address]
    exact .brk (.grow number nonzero min old order can)

/-- Couple the allocator's grant and refusal decisions while allowing each
ELF to receive its own break address. -/
theorem allocator_growth_coupling (candidate : Bool) {s t : State}
    (sourceNumber : s.reg Reg.a7 = 214)
    (sourceAddress : s.reg Reg.a0 = allocatorAddress candidate)
    (targetNumber : t.reg Reg.a7 = 214)
    (targetAddress : t.reg Reg.a0 = allocatorAddress (!candidate))
    {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (admitted : NoCompiler.Deployment.Linux.LPSStartup.Request (afterGrowth candidate).os s out) :
    ∃ grow : Bool, ∃ reply : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS,
      NoCompiler.Deployment.Linux.LPSStartup.Request (afterGrowth (!candidate)).os t reply ∧
      out = (if grow then grantReply (afterGrowth candidate).os (allocatorAddress candidate)
        else queryReply (afterGrowth candidate).os) ∧
      reply = (if grow then grantReply (afterGrowth (!candidate)).os (allocatorAddress (!candidate))
        else queryReply (afterGrowth (!candidate)).os) := by
  rcases allocator_growth_response sourceNumber sourceAddress admitted with granted | refused
  · exact ⟨true, _, allocator_growth_choice _ true targetNumber targetAddress, granted, rfl⟩
  · exact ⟨false, _, allocator_growth_choice _ false targetNumber targetAddress, refused, rfl⟩

#print axioms allocator_growth_coupling
#print axioms allocator_growth_response
#print axioms allocator_growth_choice
#print axioms allocator_growth_allowed
#print axioms allocator_growth_pages

end Person.Program.Linux.TLSBoot
