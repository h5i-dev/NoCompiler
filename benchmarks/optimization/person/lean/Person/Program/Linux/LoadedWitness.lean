import Person.Program.Linux.LoadedModel
import Person.Program.Startup.Evidence

/-! A legal handoff inhabits the nonrandomized loader profile. This
witness does not establish coverage or choose syscall outcomes. -/
set_option maxRecDepth 20000

namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment NoCompiler.Deployment.Linux

private def witnessLayout : Linux.Layout :=
  { Person.Program.Startup.Evidence.highLayout with
    auxiliary := Person.Program.Startup.Evidence.highLayout.auxiliary ++ [(7, 0)] }

private def witnessChoice : LinuxRV64.Choice := ⟨witnessLayout, fun _ => 0⟩

private abbrev witnessInput := Person.Program.Startup.Evidence.input

def witnessPolicy : Linux.Policy := ⟨0x10000, 0x1000⟩

private theorem witnessLegal (elf : Elf) (image : elf = Person.ConvHot.elfO ∨ elf = Person.ConvHot.elfR) :
    Linux.Legal witnessPolicy elf witnessInput witnessLayout := by
  rcases image with rfl | rfl
  all_goals constructor <;> try (decide +kernel)
  all_goals first
    | (intro seg member
       exact of_decide_eq_true (List.all_eq_true.mp
         (show ((Person.ConvHot.elfO.segments).all fun s =>
           decide (s.pageEnd Person.ConvHot.elfO.page ≤ witnessLayout.stackLo ∨
             witnessLayout.stackHi ≤ s.pageStart Person.ConvHot.elfO.page)) = true by decide +kernel)
         seg member))
    | (intro seg member
       exact of_decide_eq_true (List.all_eq_true.mp
         (show ((Person.ConvHot.elfR.segments).all fun s =>
           decide (s.pageEnd Person.ConvHot.elfR.page ≤ witnessLayout.stackLo ∨
             witnessLayout.stackHi ≤ s.pageStart Person.ConvHot.elfR.page)) = true by decide +kernel)
         seg member))
    | (intro _ member
       change _ ∈ ([[]] : List (List Byte)) at member
       cases List.mem_singleton.mp member
       exact List.not_mem_nil)
    | (intro pair member
       exact List.contains_iff_mem.mp (List.all_eq_true.mp
         (show (Linux.requiredAux Person.ConvHot.elfO witnessLayout).all
           witnessLayout.auxiliary.contains = true by decide +kernel) pair member))
    | (intro pair member
       exact List.contains_iff_mem.mp (List.all_eq_true.mp
         (show (Linux.requiredAux Person.ConvHot.elfR witnessLayout).all
           witnessLayout.auxiliary.contains = true by decide +kernel) pair member))

/-- Both actual ET_EXEC handoffs meet the same loader policy and enter
the existing stateful model with their respective LOAD-derived breaks. -/
noncomputable def loadedWitness (limit : Nat) : Handoff NoCompiler.Deployment.Linux.LPSStartup.OS witnessPolicy (loadedBoot limit) where
  inp := witnessInput
  inr := witnessInput
  chL := witnessChoice
  chR := witnessChoice
  fp := fun _ => 0
  osL := loadedOS Person.ConvHot.elfO witnessLayout limit
  osR := loadedOS Person.ConvHot.elfR witnessLayout limit
  legalL := witnessLegal _ (.inl rfl)
  legalR := witnessLegal _ (.inr rfl)
  coupled := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ diff => (diff rfl).elim⟩, rfl⟩
  aux := rfl
  mapped := ⟨rfl, rfl⟩

end Person.Program.Linux
