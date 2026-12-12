import Person.Program.Linux.Launch
import NoCompiler.ISA.RV64.Rel.MixedBlock
open NoCompiler.ISA.RV64

/-! The shared TLS initialization code can publish an address to
ordinary observable memory. This is a local observation condition for
any relation that carries different allocator addresses. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

/-- The exact instruction at 0xcffd8 stores the TLS link at a3+8 in
both ELF files. -/
theorem tls_link_store {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → Outcome OS → Prop} {s t : Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0xcffd8)
    (alignedStore : aligned (s.cpu.integer.reg 13 + 8) 8)
    (edge : Next (Step img perm exec syscall) s t) :
    read64 t.cpu.integer.mem (s.cpu.integer.reg 13 + 8) = s.cpu.integer.reg 14 := by
  have left : Person.Program.Original.imgL.fetch s.cpu.integer.pc = some (.compressed, 0xe698) := by
    rw [pc]
    exact (by rw [Person.Program.Original.fetchL]; decide +kernel :
      Person.Program.Original.imgL.fetch 0xcffd8#64 = some (.compressed, 0xe698#32))
  have fetch : img.fetch s.cpu.integer.pc = some (.compressed, 0xe698) := by
    rcases image with rfl | rfl
    · exact left
    · rw [← shared_fetch _ (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)]
      exact left
  have notSys : img.fetch s.cpu.integer.pc ≠ some (.ordinary, 0x73) := by
    rw [fetch]
    decide
  obtain ⟨hw, _⟩ := hardware_projection notSys edge
  have decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched (.compressed, 0xe698#32) =
      some (.integer (.store .sd 13 14 8)) := by decide +kernel
  have performed := NoCompiler.ISA.RV64.Rel.MixedBlock.execInteger_of_bound fetch decoded hw
  have effect : NoCompiler.ISA.RV64.Mixed.execInteger .compressed (.store .sd 13 14 8) s.cpu.integer =
      some ((s.cpu.integer.setMem (Machine.writeLE s.cpu.integer.mem
        (s.cpu.integer.reg 13 + 8) (s.cpu.integer.reg 14).toNat 8)).setPc 0xcffda) := by
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, pc]
    have addr : ea s.cpu.integer 13 8 = s.cpu.integer.reg 13 + 8 := rfl
    rw [addr]
    change (if aligned (s.cpu.integer.reg 13 + 8) 8 then _ else none).map _ = _
    rw [if_pos alignedStore]
    rfl
  have same := Option.some.inj (performed.symm.trans effect)
  rw [same, NoCompiler.ISA.RV64.State.setPc_mem, NoCompiler.ISA.RV64.State.setMem_mem, read64_writeLE_same]

/-- Unequal links published at the same visible address produce a
visible byte difference at this boundary. The premises concern the
reached pre-store states and do not assert their global reachability. -/
theorem tls_visible_link_difference {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {l r u v : Config OS}
    (pcL : l.cpu.integer.pc = 0xcffd8) (pcR : r.cpu.integer.pc = 0xcffd8)
    (base : l.cpu.integer.reg 13 = r.cpu.integer.reg 13)
    (alignedStore : aligned (l.cpu.integer.reg 13 + 8) 8)
    (different : l.cpu.integer.reg 14 ≠ r.cpu.integer.reg 14)
    (whereVisible : ∀ i < 8, visible (l.cpu.integer.reg 13 + 8 + BitVec.ofNat 64 i))
    (left : Next (machine model Person.Program.Original.imgL chooseL) l u)
    (right : Next (machine model Person.ConvHot.imgR chooseR) r v) :
    ∃ x, visible x ∧ u.cpu.integer.mem x ≠ v.cpu.integer.mem x := by
  classical
  have writtenL := tls_link_store (Or.inl rfl) pcL alignedStore left
  have writtenR := tls_link_store (Or.inr rfl) pcR (base ▸ alignedStore) right
  apply Classical.byContradiction
  intro same
  apply different
  rw [← writtenL, ← writtenR, ← base]
  apply congrArg (BitVec.ofNat 64)
  apply Machine.readLE_congr
  intro i hi
  exact Classical.byContradiction fun different =>
    same ⟨_, whereVisible i hi, different⟩

end Person.Program.Linux
