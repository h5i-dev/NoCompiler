import Person.Program.Replacement.Hot
import Person.Generated.HotPatch.Elf
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# `hot_patch`'s `hfalse` from `GuardFalseM` (W's note on the domains)

`GuardFalseM` (`Person.Program.Replacement.Hot`, proved by `guardFalseM_of`) is over `ConvHot.Dc`/`ConvHot.Drc`
(requant's domain `Dq` from its typed function); the generated `hot_patch` states `hfalse` over
`ConvHotGen.Elf.Dc`/`Drc` (requant as a literal range). The domains are equal (`dc_eq`, `drc_eq`).
`hfalse` asks the images' fetch to agree at every pc reached from `lk` in `Drc`; `GuardFalseM` gives
it outside `Dq`, and inside `Dq` (disjoint from the hot region, `dq_not_dc`) the generated image
fact `hfetch` gives it.
-/

namespace Person.Program.Replacement.HotFalseGenerated
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64

theorem dc_eq : Person.ConvHot.Dc = Person.Generated.HotPatch.Elf.Dc := by decide

theorem dq_eq : Person.ConvHot.Dq = [(0x8dbf4, 0x8c)] := by native_decide

theorem drc_eq : Person.ConvHot.Drc = Person.Generated.HotPatch.Elf.Drc := by
  simp only [Person.ConvHot.Drc, dq_eq, dc_eq]

theorem dq_not_dc (pc : Word) (h : Dom.mem Person.ConvHot.Dq pc) :
    ¬ Dom.mem Person.Generated.HotPatch.Elf.Dc pc := by
  rw [dq_eq] at h
  simp only [Dom.mem, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq] at h ⊢
  bv_omega

open Person.Generated.HotPatch.Elf (imgL imgR Drc Dc) in
/-- **`hfalse`** in `hot_patch`'s form, from `GuardFalseM`. -/
theorem hfalse_of (E : SysEnv) (s0 : NoCompiler.ISA.RV64.Mixed.State) (Z : Word → Prop) (K : DeadMap) (S : StackMap)
    (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop)
    (h : Person.ConvHot.GuardFalseM E imgL imgR fullDom s0 Z K S (Person.ConvHot.Prc Pt)) :
    ∀ l r, ReachedM E imgL fullDom s0 l → Entry Dc 0x8d3e8 l.integer →
      Person.ConvHot.Prc Pt Z l.integer → ¬ Person.ConvHot.GuardM l →
      AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ lk rk, Core.Run (stepM E imgL) (inP Drc) lk l' ∧
          Core.Steps (stepM E imgR) (fun u => inDom Drc u.integer) r rk ∧
          AgV (vSt K lk) (zW Z S lk) lk rk ∧ ReachedM E imgL fullDom s0 lk ∧
          (∀ u, ReachedM E imgL Drc lk u → inP Drc u →
            imgL.fetch u.integer.pc = imgR.fetch u.integer.pc) := by
  rw [← drc_eq, ← dc_eq]
  intro l r reach hent hpr hng ag l' run
  obtain ⟨lk, rk, h1, h2, h3, h4, -, h6⟩ := h l r reach hent hpr hng ag l' run
  refine ⟨lk, rk, h1, h2, h3, h4, fun u ru iu => ?_⟩
  by_cases hq : Dom.mem Person.ConvHot.Dq u.integer.pc
  · exact Person.Generated.HotPatch.Elf.hfetch _ (dq_not_dc _ hq)
  · exact h6 u ru iu hq

end Person.Program.Replacement.HotFalseGenerated

#print axioms Person.Program.Replacement.HotFalseGenerated.hfalse_of
