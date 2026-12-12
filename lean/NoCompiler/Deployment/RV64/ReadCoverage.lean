import NoCompiler.Deployment.RV64.Sys
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.ISA.RV64.Mixed (Image decodeFetched)

/-- A checked permission for the fetched operation covers every byte of its read events. -/
theorem missesRd_of_allowed {p : Perm} {Z : Word → Prop} {raw : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32}
    {op : NoCompiler.ISA.RV64.Mixed.Operation} {s : NoCompiler.ISA.RV64.Mixed.State}
    (h : NoCompiler.ISA.RV64.Mixed.Allowed p op s) (hZ : ∀ x, p.readable x → ¬ Z x) :
    ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) s, MissesRd Z e := by
  intro e he
  have ha := ((NoCompiler.ISA.RV64.Lowering.Mixed.allowed_iff (raw.1, op) s p).mp h).1 e he
  cases e with
  | wr => trivial
  | rd a n => exact fun i hi => hZ _ (ha i hi)

/-- A readable permission disjoint from the patch suffices for both forms of read avoidance.
The instruction and syscall coverage premises refer to the reached states of the mixed process. -/
theorem read_miss_of_coverage {E : SysEnv} {img : Image} {P D : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    {permission : NoCompiler.ISA.RV64.Mixed.State → Perm} {foot : State → Word → Prop} {Z : Word → Prop}
    (hZ : ∀ l x, (permission l).readable x → ¬ Z x)
    (hload : ∀ l, ReachedM E img P s0 l → inP P l → ¬ D.mem l.integer.pc →
      ∀ raw op, img.fetch l.integer.pc = some raw → decodeFetched raw = some op →
        NoCompiler.ISA.RV64.Mixed.Allowed (permission l) op l)
    (hsys : ∀ l, ReachedM E img P s0 l → img.fetch l.integer.pc = some (.ordinary, 0x00000073) →
      live l → ∀ x, foot l.integer x → (permission l).readable x) :
    MissHypM E img P s0 D Z ∧ SysMissHyp E img P s0 foot Z := by
  exact ⟨fun l hr hp hd raw op hf hi =>
    missesRd_of_allowed (raw := raw) (hload l hr hp hd raw op hf hi) (hZ l),
    fun l hr hf hl x hx => hZ l x (hsys l hr hf hl x hx)⟩

end NoCompiler.Deployment.RV64
