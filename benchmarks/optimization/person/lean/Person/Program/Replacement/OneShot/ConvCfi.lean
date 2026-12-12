import Person.Program.Replacement.OneShot.Resume
open NoCompiler.ISA.RV64

namespace Person.Program.Replacement.OneShot.ConvCfi
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf Person.Program.Original
open Person.ConvHot (Dc ec elfP)

/-- Halfwords in the original text whose static decodings target the new segment. -/
def exceptions : List Word := [0xb0662, 0xd3048, 0xd30c8]

section
set_option maxRecDepth 100000
theorem walk_0 : walkT (chkLeafS 0x8341c 0x7241c 0x5974c 1000336 Dc ec exceptions [] 0x7241c 0x80000) 0x7241c 0x80000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_1 : walkT (chkLeafS 0x8341c 0x7241c 0x5974c 1000336 Dc ec exceptions [] 0x80000 0x8c000) 0x80000 0x8c000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_2 : walkT (chkLeafS 0x8341c 0x7241c 0x5974c 1000336 Dc ec exceptions [] 0x8c000 0x98000) 0x8c000 0x98000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_3 : walkT (chkLeafS 0x8341c 0x7241c 0x5974c 1000336 Dc ec exceptions [] 0x98000 0xa4000) 0x98000 0xa4000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_4 : walkT (chkLeafS 0x8341c 0x7241c 0x5974c 1000336 Dc ec exceptions [] 0xa4000 0xb0000) 0xa4000 0xb0000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_5 : walkT (chkLeafS 0x8341c 0x7241c 0x5974c 1000336 Dc ec exceptions [] 0xb0000 0xbc000) 0xb0000 0xbc000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_6 : walkT (chkLeafS 0x8341c 0x7241c 0x5974c 1000336 Dc ec exceptions [] 0xbc000 0xc8000) 0xbc000 0xc8000 17 origTree 0 0 = true := by
  decide +kernel
theorem walk_7 : walkT (chkLeafS 0x8341c 0x7241c 0x5974c 1000336 Dc ec exceptions [] 0xc8000 0xcbb68) 0xc8000 0xcbb68 17 origTree 0 0 = true := by
  decide +kernel
end

theorem walks (x : Nat) (h1 : 0x7241c ≤ x) (h2 : x < 0x7241c + 0x5974c) : ∃ lo hi, lo ≤ x ∧ x < hi ∧
    walkT (chkLeafS 0x8341c 0x7241c 0x5974c 1000336 Dc ec exceptions [] lo hi) lo hi 17 origTree 0 0 = true := by
  by_cases h0 : x < 0x80000
  · exact ⟨_, _, (by omega : 0x7241c ≤ x), h0, walk_0⟩
  by_cases h1 : x < 0x8c000
  · exact ⟨_, _, (by omega : 0x80000 ≤ x), h1, walk_1⟩
  by_cases h2 : x < 0x98000
  · exact ⟨_, _, (by omega : 0x8c000 ≤ x), h2, walk_2⟩
  by_cases h3 : x < 0xa4000
  · exact ⟨_, _, (by omega : 0x98000 ≤ x), h3, walk_3⟩
  by_cases h4 : x < 0xb0000
  · exact ⟨_, _, (by omega : 0xa4000 ≤ x), h4, walk_4⟩
  by_cases h5 : x < 0xbc000
  · exact ⟨_, _, (by omega : 0xb0000 ≤ x), h5, walk_5⟩
  by_cases h6 : x < 0xc8000
  · exact ⟨_, _, (by omega : 0xbc000 ≤ x), h6, walk_6⟩
  · exact ⟨_, _, (by omega : 0xc8000 ≤ x), (by omega : x < 0xcbb68), walk_7⟩

private theorem scan (pc : Word) : cfiOkS imgL.fetch Dc ec exceptions [] pc = true := by
  rw [fetchL, Person.Generated.Scan.Cfi.getL_tree]
  exact cfiOkS_of_walks (by decide) (by decide) (by decide) (by decide) (by decide) walks pc

theorem cfi {E : SysEnv} {inp : Linux.Input} {ch : LinuxRV64.Choice} {fp : Reg → Word}
    {foot : State → Word → Prop} {regs : State → List Reg}
    (hloc : EnvRegs E foot regs)
    (hj : JumpEntryHyp E imgL fullDom (initM elfP inp ch fp) Dc ec)
    (hx : DynXHyp E imgL fullDom (initM elfP inp ch fp) exceptions) :
    CfiHyp E imgL fullDom (initM elfP inp ch fp) Dc ec := by
  refine cfiHyp_of_scanS scan (atEntry_of_out ?_) (fun _ => ?_)
    (dynHyp_of_jump hloc Person.Program.Replacement.OneShot.Resume.conv hj) hx
  · rw [initM_pc, Person.ConvHot.elfP, patchElf_entry]
    change ¬ Dc.mem 0x8341c
    decide
  · rw [initM_pc, Person.ConvHot.elfP, patchElf_entry]
    change (0x8341c : Word) ∉ exceptions
    decide

end Person.Program.Replacement.OneShot.ConvCfi
