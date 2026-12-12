import Person.Fast.LeftRankZero
import Person.Fast.FirstCellInputs
open NoCompiler.ISA.RV64

/-! Entry pointer words saved by the original prelude, as consumed by
the repeated left cell. -/
namespace Person.Fast.LeftSharedSlots
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open Person.Fast.PersonFullUse
open Person.Conv.FinalImage (cLc)
open FirstCellInputs (blockWords)

def pointerSlots : List (Word × Nat) :=
  [(80, 36), (88, 14), (96, 16), (104, 37), (120, 29), (136, 38),
    (160, 11), (168, 12), (176, 17)]

def pointerWord (s : State) (i : Nat) : Word :=
  if i = 36 then s.reg 15 else if i = 37 then s.reg 13 else if i = 38 then Person.ConvGuard.oshP s
  else blockWords s i

private def stackSlot (off : Word) : Tm :=
  nf (.rop .add (.var 2) (.lit (off - 352)))

private def entryArg (i : Nat) : Tm :=
  if i = 29 then .ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 16))
  else if i = 17 then .ld .ld (.mvar 0) (.var 2)
  else if i = 36 then .var 15 else if i = 37 then .var 13
  else if i = 38 then .ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 8)) else .var i

private theorem checked : Heads.leftOutputs.all (fun o =>
    if o.1.pc == some 0x8d69c then
      (get o.1 2 == .rop .add (.var 2) (.lit (0#64 - 352#64))) &&
      pointerSlots.all (fun p => nf (.ld .ld o.1.mem (stackSlot p.1)) == entryArg p.2)
    else true) = true := by
  decide +kernel

structure Holds (s u : State) : Prop where
  sp : u.reg 2 = s.reg 2 - 352#64
  saved : ∀ p ∈ pointerSlots, loadVal .ld u.mem (u.reg 2 + p.1) = pointerWord s p.2

theorem of_output {s u : State} {o : Rel.Side × Path}
    (member : o ∈ Heads.leftOutputs) (pc : o.1.pc = some 0x8d69c)
    (rep : Rep (mach cLc) 1 (Gen.entryEnv (M := mach cLc) s) o.1 u) :
    Holds s u := by
  have pins := List.all_eq_true.mp checked o member
  simp only [pc, beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq] at pins
  let ρ := Gen.entryEnv (M := mach cLc) s
  have sp : u.reg 2 = s.reg 2 - 352#64 := by
    have reg := rep.2.2.1 2 (by decide)
    rw [pins.1] at reg
    change u.reg 2 = s.reg 2 + (0#64 - 352#64) at reg
    rw [reg]
    bv_omega
  have memory : u.mem = o.1.mem.M ρ := rep.2.2.2.2.1
  refine ⟨sp, ?_⟩
  intro p hp
  have term := beq_iff_eq.mp (List.all_eq_true.mp pins.2 p hp)
  have word := congrArg (Tm.W ρ) term
  rw [nf_W] at word
  change loadVal .ld (o.1.mem.M ρ) ((stackSlot p.1).W ρ) = _ at word
  rw [stackSlot, nf_W] at word
  change loadVal .ld (o.1.mem.M ρ) (s.reg 2 + (p.1 - 352#64)) = _ at word
  rw [memory, sp]
  have addr : s.reg 2 - 352#64 + p.1 = s.reg 2 + (p.1 - 352#64) := by bv_omega
  rw [addr, word]
  simp only [pointerSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

#print axioms of_output
end Person.Fast.LeftSharedSlots
