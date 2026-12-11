import NoCompiler.Deployment.Linux.Handoff

namespace NoCompiler.Deployment.Linux
open NoCompiler

/-- A legal initial stack is disjoint from protected bytes covered by the handoff ELF's LOAD pages.
The coverage premise is for this ELF, and the result concerns the initial layout. -/
theorem Legal.stack_avoids_loaded_bytes {policy : Policy} {elf : Elf} {input : Input}
    {layout : Layout} (legal : Legal policy elf input layout) {Z : Word → Prop}
    (loaded : ∀ x, Z x → ∃ seg ∈ elf.segments, seg.pagesContain elf.page x.toNat = true)
    {x : Word} (stack : stackContains layout x = true) : ¬ Z x := by
  intro hz
  obtain ⟨seg, hm, hs⟩ := loaded x hz
  have disjoint := legal.disjoint seg hm
  simp only [stackContains, decide_eq_true_eq] at stack
  have inside := of_decide_eq_true hs
  change seg.pageStart elf.page ≤ x.toNat ∧ x.toNat < seg.pageEnd elf.page at inside
  omega

end NoCompiler.Deployment.Linux
