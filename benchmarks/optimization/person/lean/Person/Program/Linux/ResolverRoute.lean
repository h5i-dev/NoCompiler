import Person.Program.Linux.SharedRoute
import Person.Program.Dispatch.ResolverRegistration

/-! Runtime resolver provenance at the shared startup boundary. The
linked initializer stores the zero count on both actual processes. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64
open Person.Program.Dispatch.ResolverRegistration (initialize_resolver)
open Person.Program.Replacement.OneShot.Elf (Zp Zall)

theorem resolver_initialization_pair {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {osRel : OS → OS → Prop}
    {l r u v : Config OS}
    (related : SharedPhase osRel (.current l) (.current r))
    (pc : l.cpu.integer.pc = 0x83588)
    (alignedCount : aligned (l.cpu.integer.reg 2 + 528) 4)
    (stepL : Next (machine model Person.Program.Original.imgL chooseL) l u)
    (stepR : Next (machine model Person.ConvHot.imgR chooseR) r v) :
    SharedPhase osRel (.current u) (.current v) ∧
      u.cpu.integer.pc = 0x8358c ∧ v.cpu.integer.pc = 0x8358c ∧
      Person.Program.Dispatch.ResolverRegistration.Lookup.registeredConv
        (u.cpu.integer.setReg 10 (u.cpu.integer.reg 2 + 240)) ∧
      Person.Program.Dispatch.ResolverRegistration.Lookup.registeredConv
        (v.cpu.integer.setReg 10 (v.cpu.integer.reg 2 + 240)) := by
  have initialPC : l.cpu.integer.pc = r.cpu.integer.pc := agm_pc related.1
  have rightPC := initialPC.symm.trans pc
  have initialSP : l.cpu.integer.reg 2 = r.cpu.integer.reg 2 := agm_reg related.1 2
  have left := initialize_resolver (Or.inl rfl) pc alignedCount stepL
  have right := initialize_resolver (Or.inr rfl) rightPC (initialSP ▸ alignedCount) stepR
  have word : Person.Program.Original.imgL.fetch 0x83588#64 = some (.ordinary, 0x20012823) := by
    rw [Person.Program.Original.fetchL]
    decide +kernel
  have fetchL := (congrArg Person.Program.Original.imgL.fetch pc).trans word
  have sameAt : Person.Program.Original.imgL.fetch 0x83588#64 = Person.ConvHot.imgR.fetch 0x83588#64 :=
    shared_fetch _ (by decide +kernel) (by decide +kernel)
  have fetchR := (congrArg Person.ConvHot.imgR.fetch rightPC).trans (sameAt.symm.trans word)
  have noneL : Person.Program.Original.imgL.fetch l.cpu.integer.pc ≠ some (.ordinary, 0x73) := by
    rw [fetchL]
    decide
  have noneR : Person.ConvHot.imgR.fetch r.cpu.integer.pc ≠ some (.ordinary, 0x73) := by
    rw [fetchR]
    decide
  obtain ⟨hwL, osL⟩ := hardware_projection noneL stepL
  obtain ⟨hwR, osR⟩ := hardware_projection noneR stepR
  have codeEq : Person.Program.Original.imgL.fetch l.cpu.integer.pc = Person.ConvHot.imgR.fetch l.cpu.integer.pc := by
    rw [pc]
    exact sameAt
  have misses : ∀ raw op, Person.Program.Original.imgL.fetch l.cpu.integer.pc = some raw →
      NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op →
      ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) l.cpu, MissesRd (fun x => Zp x ∨ Zall x) e := by
    intro raw op fetched decoded e member
    rw [fetchL] at fetched
    cases fetched
    have decode : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x20012823) =
        some (.integer (.store .sw 2 0 528)) := by decide
    rw [decode] at decoded
    cases decoded
    cases e with
    | wr => trivial
    | rd =>
      obtain ⟨_, _, load, _⟩ := evs_rd member
      cases load
  obtain ⟨v', matched, agree⟩ := step_congrM hwL codeEq misses related.1
  have sameState := NoCompiler.ISA.RV64.Mixed.Step.deterministic matched hwR
  rw [sameState] at agree
  have exits : u.cpu.integer.exit = v.cpu.integer.exit := agm_exit agree
  refine ⟨⟨agree, ?_, congrArg (Option.map Stop.exit) exits, ?_⟩,
    left.1, right.1, left.2.2.2, right.2.2.2⟩
  · change osRel u.os v.os
    rw [osL, osR]
    exact related.2.1
  · change u.cpu.integer.exit = none ↔ v.cpu.integer.exit = none
    rw [exits]

end Person.Program.Linux
