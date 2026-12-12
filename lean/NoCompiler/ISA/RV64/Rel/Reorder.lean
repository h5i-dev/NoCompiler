import NoCompiler.Rel.Reorder.Core
import NoCompiler.ISA.RV64.Rel.Replacement.Congr
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
RV64 bridge of the reorder rule: a unit's byte at its cell does not depend on what the out region
and the zone hold at the unit's start (`unit_transport`).

A unit runs under a permission (the typed checker's, from the signature: the `ro` borrows and the
`rw` out borrow) whose readable bytes miss out ∪ zone. Started instead from a state equal to it
but for memory in out ∪ zone other than the cell `x` (the initial memory, say: `trace_agree`'s
per-cell hypothesis gives exactly that agreement), it runs to a state with the same byte at `x`
(`run_congrZ` with the zone `(out ∪ Z) \ {x}`). So the per-cell certificate may compare the two
sides' units from the same memory.
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Machine NoCompiler.ISA.RV64.Rel.Replacement.Congr

/-- **Transport of a unit's cell byte.** -/
theorem unit_transport {c : Code} {P : Perm} {D : Dom} {Q : State → Prop}
    {Out Z : Word → Prop} (hP : ∀ y, P.readable y → ¬ Out y ∧ ¬ Z y)
    (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall)
    {u u' : State} (run : Core.Run (stepOf c) (inDom D) u u')
    (h : Core.Exec (Step c P) (inDom D) Q u) (x : Word) {t : State}
    (ag : AgZ (fun y => (Out y ∨ Z y) ∧ y ≠ x) u t) :
    ∃ t', Core.Run (stepOf c) (inDom D) t t' ∧ t'.mem x = u'.mem x := by
  obtain ⟨t', run', ag'⟩ := run_congrZ (Z := fun y => (Out y ∨ Z y) ∧ y ≠ x)
    (fun y hy hz => by
      have := hP y hy
      rcases hz.1 with h | h
      · exact this.1 h
      · exact this.2 h) hne run h ag
  exact ⟨t', run', (ag'.mem x fun h => h.2 rfl).symm⟩

end NoCompiler.Rel.Reorder
