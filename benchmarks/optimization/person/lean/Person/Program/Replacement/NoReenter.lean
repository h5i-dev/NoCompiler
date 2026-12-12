import Person.Program.Replacement.Hot
import Person.Program.Original
import Person.Program.Replacement.HotFalseGenerated
import NoCompiler.Deployment.RV64.ControlFlow.NoReenter
import NoCompiler.Deployment.RV64.OutOfPlace.Basic

/-!
# conv's fallback never re-enters the patch: the static part

The original's words of conv's body after its first instruction (`[0x8d3ec, 0x8db84)`) and of
requant are no `ecall` and have no static successor in the patch's domain `Dc` (`succOutB`).
With H-cfi and H-call for `Dc` (conv entered at its entry only, by a dynamic jump only from its
call sites, none in `Drc`), `noReenter` gives `hnore`.
-/
namespace Person.Program.Replacement.NoReenter
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64.Elf
open Person.ConvHot (Dc Drc ec)
open Person.Program.Original (imgL)

theorem body_scan : scan2 (succOutB (fetchG Person.Program.Original.getL 0x8341c) Dc) 0x8d3ec 972 = true := by
  decide +kernel

theorem rq_scan : scan2 (succOutB (fetchG Person.Program.Original.getL 0x8341c) Dc) 0x8dbf4 70 = true := by
  decide +kernel

/-- `succOutB` holds at an odd pc (nothing is fetched there). -/
theorem succOut_odd {pc : Word} (ha : ¬ aligned pc 2) :
    succOutB (fetchG Person.Program.Original.getL 0x8341c) Dc pc = true := by
  simp [succOutB, fetchG, ha]

/-- conv's one call site (`auipc ra; jalr ra` to `0x8d3e8`), outside `Drc`. -/
def convCalls : List Word := [0x8be14]

/-- **`hnore`**, from conv's H-cfi and H-call: the original's run of conv's body after its first
    instruction never reaches the patch's domain. -/
theorem hnore_of {E : SysEnv} {s0 : NoCompiler.ISA.RV64.Mixed.State} (hcfic : CfiHyp E imgL fullDom s0 Dc ec)
    (hcallc : CallHyp E imgL fullDom s0 Dc ec convCalls) :
    ∀ lk : NoCompiler.ISA.RV64.Mixed.State, lk.integer.pc = 0x8d3ec#64 → ReachedM E imgL fullDom s0 lk →
      ∀ u, ReachedM E imgL Drc lk u → inP Drc u → ¬ Dc.mem u.integer.pc := by
  intro lk hpc hr u ru hu
  refine noReenter hcfic hcallc (fun _ _ => fullDom_mem _) ?_ ?_ hr ?_ ru hu
  · intro pc hD hnD
    rw [Person.Program.Original.fetchL]
    simp only [Drc, NoCompiler.Deployment.RV64.OutOfPlace.dom_mem_append] at hD
    rcases hD with (hD | hD) | hD
    · exact absurd hD hnD
    · exact scan2_region body_scan (by decide) (by decide) (fun _ ha => succOut_odd ha) pc hD
    · rw [Person.Program.Replacement.HotFalseGenerated.dq_eq] at hD
      exact scan2_region rq_scan (by decide) (by decide) (fun _ ha => succOut_odd ha) pc hD
  · intro c hc
    simp only [convCalls, List.mem_singleton] at hc
    subst hc; native_decide
  · rw [hpc]; native_decide

end Person.Program.Replacement.NoReenter
