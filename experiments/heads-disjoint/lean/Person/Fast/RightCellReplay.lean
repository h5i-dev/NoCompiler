import Person.Conv.FastPath.Prelude.ReplayMatches
import Person.Conv.FastPath.Prelude.ReplayEndpoints
import Person.Conv.FastPath.Right.Segment
import Person.Fast.PackDot
import NoCompiler.Core.ReplaySummary
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

set_option maxRecDepth 60000
set_option maxHeartbeats 1200000

namespace Person.Fast.RightCellReplay.Advance
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e3b4, #[0x05813583#32, 0x00258593#32, 0x04813803#32, 0x03813503#32, 0x00a80833#32, 0x05013503#32, 0x00250513#32, 0x04a13823#32, 0x08013503#32, 0x04b13c23#32, 0x12a5de63#32, 0x03a05c63#32, 0x08810513#32, 0x01813583#32, 0x00080613#32, 0x01a606b3#32, 0x00068683#32, 0x00060703#32, 0x01869693#32, 0x00e686b3#32, 0x00d53023#32, 0x00850513#32, 0xfff58593#32, 0x00160613#32, 0xfc059ee3#32, 0x05013423#32, 0x04013503#32, 0xf8050ae3#32, 0x05813503#32, 0x00251513#32, 0x00ac05b3#32, 0x06b13423#32, 0x02013603#32, 0x00a605b3#32, 0x06b13c23#32, 0x02813583#32, 0x00a58933#32, 0x00456513#32, 0x00ac06b3#32, 0x06d13023#32, 0x00a60b33#32, 0x00a589b3#32, 0x03013a83#32, 0x05013b83#32, 0x01013a03#32, 0x03c0006f#32, 0x000b2583#32, 0x0009a603#32, 0x0004051b#32, 0xfff7f097#32, 0x77c080e7#32, 0x0195053b#32, 0x0bb56533#32, 0x0a954533#32, 0x00ab8023#32, 0xfffa0a13#32, 0x08013503#32, 0x00ab8bb3#32, 0x01aa8ab3#32, 0xf00a0ae3#32]⟩
def cuts : List (Word × Nat) := [(0x10e3b4, 1), (0x10e3f0, 1), (0x10e4a4, 1), (0x10e518, 1)]
def entry : Word := 0x10e480
def fuel : Nat := 100
def tree : Gen.Replay :=
  (.next 0x10e480 0x0195053b (.next 0x10e484 0x0bb56533 (.next 0x10e488 0x0a954533 (.next 0x10e48c 0x00ab8023 (.next 0x10e490 0xfffa0a13 (.next 0x10e494 0x08013503 (.next 0x10e498 0x00ab8bb3 (.next 0x10e49c 0x01aa8ab3 (.fork 0x10e4a0 0xf00a0ae3 (.stop (some 0x10e3b4)) (.stop (some 0x10e4a4)))))))))))
def seed : Path := factsPath []
def outcomes :=
  (Person.Fast.PersonFullUse.play code Person.ConvHot.Drc cuts fuel entry seed tree).getD []

theorem accepted :
    (Person.Fast.PersonFullUse.play code Person.ConvHot.Drc cuts fuel entry seed tree).isSome = true := by
  decide +kernel

theorem checked :
    Person.Fast.PersonFullUse.play code Person.ConvHot.Drc cuts fuel entry seed tree = some outcomes :=
  Gen.replayOut_eq_some accepted

theorem linked : ∀ pc w, code.fetch pc = some w → Person.Conv.FinalImage.cRcF.fetch pc = some w :=
  Person.Fast.PersonFinalMatches.rightMatched (by decide +kernel) (by decide) (by decide)

#print axioms checked
#print axioms linked
end Person.Fast.RightCellReplay.Advance
namespace Person.Fast.RightCellReplay.Advance
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)

private def resultByte : Tm :=
  .rop .min (.rop .max (.rwop .addw (.var 10) (.var 25)) (.var 27)) (.var 9)

def unchanged : List Nat := [2, 9, 18, 19, 22, 24, 25, 26, 27]

private theorem effectsRegs : outcomes.all (fun o =>
    (unchanged.all (fun r => norm (get o.1 r) == .var r)) &&
    (norm (get o.1 21) == norm (.rop .add (.var 21) (.var 26))) &&
    (get o.1 1 == .var 1) &&
    (norm (get o.1 23) == norm
      (.rop .add (.var 23) (.ld .ld o.1.mem (.rop .add (.var 2) (.lit 128)))))) =
    true := by decide +kernel

private theorem bounded : unchanged.all (fun r => decide (r < 32)) = true := by decide

def Registers (s u : State) : Prop :=
  (∀ r ∈ unchanged, Rel.regN u r = Rel.regN s r) ∧
    u.reg 21 = s.reg 21 + s.reg 26 ∧
    (u.reg 23 = s.reg 23 + loadVal .ld u.mem (s.reg 2 + 128)) ∧
    u.exit = none ∧ aligned (u.reg 1) 4

private theorem effects : outcomes.all (fun o =>
    (o.1.pc == some 0x10e4a4 || o.1.pc == some 0x10e3b4) &&
    (norm (get o.1 20) == norm (.rop .add (.var 20) (.lit 0xffffffffffffffff))) &&
    (norm o.1.mem == norm (.st 1 (.mvar 0) (.var 23) resultByte))) = true := by
  decide +kernel

def OddPost (s u : State) : Prop :=
  (u.pc = 0x10e4a4 ∨ u.pc = 0x10e3b4) ∧
  u.reg 20 = s.reg 20 - 1#64 ∧
  u.mem = Machine.writeLE s.mem (s.reg 23)
    (evalR .min (evalR .max (evalRW .addw (s.reg 10) (s.reg 25)) (s.reg 27)) (s.reg 9)).toNat 1 ∧
  Registers s u

/-- After the odd requant returns, the actual instructions write the
odd byte and advance the pixel countdown up to the next checked cut. -/
theorem writes_odd_byte {s finish : State} {n : Nat}
    (pc : s.pc = 0x10e480) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) n s finish) :
    ∃ u m, OddPost s u ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) m u finish ∧ m < n := by
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s entry pc live trivial
  refine applyPlan (Post := OddPost s) linked accepted rep link (by simp [seed, factsPath, Path.Holds]) run ?_
  intro o member _ u hu
  change o ∈ outcomes at member
  have pins := List.all_eq_true.mp effects o member
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at pins
  obtain ⟨⟨endpoint, counter⟩, store⟩ := pins
  let ρ := Gen.entryEnv (M := mach cRcF) s
  have countdown := hu.2.2.1 20 (by decide)
  have eq := congrArg (Tm.W ρ) counter
  rw [norm_W, norm_W] at eq
  rw [eq] at countdown
  change u.reg 20 = s.reg 20 + 0xffffffffffffffff#64 at countdown
  have memory : u.mem = o.1.mem.M ρ := hu.2.2.2.2.1
  have eq := congrArg (Tm.M ρ) store
  rw [show (norm o.1.mem).M ρ = o.1.mem.M ρ from congrArg V.M (norm_eval ρ _),
    show (norm (.st 1 (.mvar 0) (.var 23) resultByte)).M ρ =
      (Tm.st 1 (.mvar 0) (.var 23) resultByte).M ρ from congrArg V.M (norm_eval ρ _)] at eq
  refine ⟨endpoint.elim (fun h => .inl (pc_of_output hu h)) (fun h => .inr (pc_of_output hu h)),
    (countdown.trans (by bv_omega)), memory.trans eq, ?_⟩

  have pins := List.all_eq_true.mp effectsRegs o member
  simp only [Bool.and_eq_true, beq_iff_eq] at pins
  have word (r : Nat) (hr : r < 32) {t : Tm}
      (eq : norm (get o.1 r) = norm t) : Rel.regN u r = t.W ρ := by
    have hw := hu.2.2.1 r hr
    change Rel.regN u r = (get o.1 r).W ρ at hw
    have term := congrArg (Tm.W ρ) eq
    rw [norm_W, norm_W] at term
    exact hw.trans term
  refine ⟨?_, word 21 (by decide) pins.1.1.2, ?_, hu.2.1, ?_⟩
  · intro r member
    have hr := of_decide_eq_true (List.all_eq_true.mp bounded r member)
    have pin := beq_iff_eq.mp (List.all_eq_true.mp pins.1.1.1 r member)
    have h := word r hr (t := .var r) (pin.trans (by rfl))
    change Rel.regN u r = Gen.regN (M := mach cRcF) s r at h
    unfold Gen.regN at h
    simp only [ite_eq_left hr] at h
    exact h
  · have h := word 23 (by decide) pins.2
    have mem : u.mem = o.1.mem.M ρ := hu.2.2.2.2.1
    change u.reg 23 = s.reg 23 + loadVal .ld (o.1.mem.M ρ) (s.reg 2 + 128) at h
    rw [← mem] at h
    exact h
  · have keep := hu.2.2.1 1 (by decide)
    rw [pins.1.2] at keep
    change u.reg 1 = s.reg 1 at keep
    exact keep.symm ▸ link

#print axioms writes_odd_byte
end Person.Fast.RightCellReplay.Advance

namespace Person.Fast.RightCellReplay.EvenArgs
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e4b8, #[0x02851593#32, 0x4285d713#32, 0x00070693#32, 0x000c0863#32, 0x06813583#32, 0x0005a583#32, 0x00e586bb#32, 0x07813583#32, 0x0005a583#32, 0x00092603#32, 0x40e50533#32, 0x01855413#32, 0x00068513#32, 0xfff7f097#32, 0x708080e7#32]⟩
def cuts : List (Word × Nat) := [(0x8dbf4, 1)]
def entry : Word := 0x10e4b8
def fuel : Nat := 100
def tree : Gen.Replay :=
  (.next 0x10e4b8 0x02851593 (.next 0x10e4bc 0x4285d713 (.next 0x10e4c0 0x00070693 (.fork 0x10e4c4 0x000c0863 (.next 0x10e4d4 0x07813583 (.next 0x10e4d8 0x0005a583 (.next 0x10e4dc 0x00092603 (.next 0x10e4e0 0x40e50533 (.next 0x10e4e4 0x01855413 (.next 0x10e4e8 0x00068513 (.next 0x10e4ec 0xfff7f097 (.next 0x10e4f0 0x708080e7 (.stop (some 0x8dbf4)))))))))) (.next 0x10e4c8 0x06813583 (.next 0x10e4cc 0x0005a583 (.next 0x10e4d0 0x00e586bb (.next 0x10e4d4 0x07813583 (.next 0x10e4d8 0x0005a583 (.next 0x10e4dc 0x00092603 (.next 0x10e4e0 0x40e50533 (.next 0x10e4e4 0x01855413 (.next 0x10e4e8 0x00068513 (.next 0x10e4ec 0xfff7f097 (.next 0x10e4f0 0x708080e7 (.stop (some 0x8dbf4)))))))))))))))))
def seed : Path := factsPath []
def outcomes :=
  (Person.Fast.PersonFullUse.play code Person.ConvHot.Drc cuts fuel entry seed tree).getD []

theorem accepted :
    (Person.Fast.PersonFullUse.play code Person.ConvHot.Drc cuts fuel entry seed tree).isSome = true := by
  decide +kernel

theorem linked : ∀ pc w, code.fetch pc = some w → Person.Conv.FinalImage.cRcF.fetch pc = some w :=
  Person.Fast.PersonFinalMatches.rightMatched (by decide +kernel) (by decide) (by decide)

end Person.Fast.RightCellReplay.EvenArgs

namespace Person.Fast.RightCellReplay.OddArgs
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e46c, #[0x000b2583#32, 0x0009a603#32, 0x0004051b#32, 0xfff7f097#32, 0x77c080e7#32, 0x0195053b#32, 0x0bb56533#32, 0x0a954533#32, 0x00ab8023#32, 0xfffa0a13#32, 0x08013503#32, 0x00ab8bb3#32, 0x01aa8ab3#32, 0xf00a0ae3#32, 0x08810593#32, 0x000a8513#32, 0x07013603#32, 0x00000097#32, 0x0a8080e7#32, 0x02851593#32, 0x4285d713#32, 0x00070693#32, 0x000c0863#32, 0x06813583#32, 0x0005a583#32, 0x00e586bb#32, 0x07813583#32, 0x0005a583#32, 0x00092603#32, 0x40e50533#32, 0x01855413#32, 0x00068513#32, 0xfff7f097#32, 0x708080e7#32, 0x0195053b#32, 0x0bb56533#32, 0x0a954533#32, 0xfeab8fa3#32, 0xf60c04e3#32, 0x06013503#32, 0x00052503#32, 0x0085043b#32, 0xf59ff06f#32]⟩
def cuts : List (Word × Nat) := [(0x8dbf4, 1)]
def entry : Word := 0x10e4f4
def fuel : Nat := 100
def tree : Gen.Replay :=
  (.next 0x10e4f4 0x0195053b (.next 0x10e4f8 0x0bb56533 (.next 0x10e4fc 0x0a954533 (.next 0x10e500 0xfeab8fa3 (.fork 0x10e504 0xf60c04e3 (.next 0x10e46c 0x000b2583 (.next 0x10e470 0x0009a603 (.next 0x10e474 0x0004051b (.next 0x10e478 0xfff7f097 (.next 0x10e47c 0x77c080e7 (.stop (some 0x8dbf4))))))) (.next 0x10e508 0x06013503 (.next 0x10e50c 0x00052503 (.next 0x10e510 0x0085043b (.next 0x10e514 0xf59ff06f (.next 0x10e46c 0x000b2583 (.next 0x10e470 0x0009a603 (.next 0x10e474 0x0004051b (.next 0x10e478 0xfff7f097 (.next 0x10e47c 0x77c080e7 (.stop (some 0x8dbf4))))))))))))))))
def seed : Path := factsPath []
def outcomes :=
  (Person.Fast.PersonFullUse.play code Person.ConvHot.Drc cuts fuel entry seed tree).getD []

theorem accepted :
    (Person.Fast.PersonFullUse.play code Person.ConvHot.Drc cuts fuel entry seed tree).isSome = true := by
  decide +kernel

theorem linked : ∀ pc w, code.fetch pc = some w → Person.Conv.FinalImage.cRcF.fetch pc = some w :=
  Person.Fast.PersonFinalMatches.rightMatched (by decide +kernel) (by decide) (by decide)

end Person.Fast.RightCellReplay.OddArgs

namespace Person.Fast.RightCellReplay.NextPair
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e3b4, #[0x05813583#32, 0x00258593#32, 0x04813803#32, 0x03813503#32, 0x00a80833#32, 0x05013503#32, 0x00250513#32, 0x04a13823#32, 0x08013503#32, 0x04b13c23#32, 0x12a5de63#32, 0x03a05c63#32, 0x08810513#32, 0x01813583#32, 0x00080613#32, 0x01a606b3#32, 0x00068683#32, 0x00060703#32, 0x01869693#32, 0x00e686b3#32, 0x00d53023#32, 0x00850513#32, 0xfff58593#32, 0x00160613#32, 0xfc059ee3#32, 0x05013423#32, 0x04013503#32, 0xf8050ae3#32, 0x05813503#32, 0x00251513#32, 0x00ac05b3#32, 0x06b13423#32, 0x02013603#32, 0x00a605b3#32, 0x06b13c23#32, 0x02813583#32, 0x00a58933#32, 0x00456513#32, 0x00ac06b3#32, 0x06d13023#32, 0x00a60b33#32, 0x00a589b3#32, 0x03013a83#32, 0x05013b83#32, 0x01013a03#32, 0x03c0006f#32, 0x000b2583#32, 0x0009a603#32, 0x0004051b#32, 0xfff7f097#32, 0x77c080e7#32, 0x0195053b#32, 0x0bb56533#32, 0x0a954533#32, 0x00ab8023#32, 0xfffa0a13#32, 0x08013503#32, 0x00ab8bb3#32, 0x01aa8ab3#32, 0xf00a0ae3#32, 0x08810593#32, 0x000a8513#32, 0x07013603#32, 0x00000097#32, 0x0a8080e7#32, 0x02851593#32, 0x4285d713#32, 0x00070693#32, 0x000c0863#32, 0x06813583#32, 0x0005a583#32, 0x00e586bb#32, 0x07813583#32, 0x0005a583#32, 0x00092603#32, 0x40e50533#32, 0x01855413#32, 0x00068513#32, 0xfff7f097#32, 0x708080e7#32, 0x0195053b#32, 0x0bb56533#32, 0x0a954533#32, 0xfeab8fa3#32, 0xf60c04e3#32, 0x06013503#32, 0x00052503#32, 0x0085043b#32, 0xf59ff06f#32]⟩
def cuts : List (Word × Nat) := [(0x10e3b4, 1), (0x10e3f0, 1), (0x10e418, 1), (0x10e4a4, 1), (0x10e518, 1)]
def entry : Word := 0x10e3b4
def fuel : Nat := 120
def tree : Gen.Replay :=
  (.next 0x10e3b4 0x05813583 (.next 0x10e3b8 0x00258593 (.next 0x10e3bc 0x04813803 (.next 0x10e3c0 0x03813503 (.next 0x10e3c4 0x00a80833 (.next 0x10e3c8 0x05013503 (.next 0x10e3cc 0x00250513 (.next 0x10e3d0 0x04a13823 (.next 0x10e3d4 0x08013503 (.next 0x10e3d8 0x04b13c23 (.fork 0x10e3dc 0x12a5de63 (.stop (some 0x10e518)) (.fork 0x10e3e0 0x03a05c63 (.stop (some 0x10e418)) (.next 0x10e3e4 0x08810513 (.next 0x10e3e8 0x01813583 (.next 0x10e3ec 0x00080613 (.stop (some 0x10e3f0)))))))))))))))))
def seed : Path := factsPath []
def outcomes :=
  (Person.Fast.PersonFullUse.play code Person.ConvHot.Drc cuts fuel entry seed tree).getD []

theorem accepted :
    (Person.Fast.PersonFullUse.play code Person.ConvHot.Drc cuts fuel entry seed tree).isSome = true := by
  decide +kernel

theorem linked : ∀ pc w, code.fetch pc = some w → Person.Conv.FinalImage.cRcF.fetch pc = some w :=
  Person.Fast.PersonFinalMatches.rightMatched (by decide +kernel) (by decide) (by decide)

end Person.Fast.RightCellReplay.NextPair

namespace Person.Fast.RightCellReplay

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open PersonFullUse PersonEndpointUse
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)

abbrev Prefix (s : State) (P : State → Prop) :=
  Core.ReplayPrefixOn (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) (inDom Drc) s P

private def finishByte : Tm :=
  .rop .min (.rop .max (.rwop .addw (.var 10) (.var 25)) (.var 27)) (.var 9)

private theorem evenEffects : EvenArgs.outcomes.all (fun o =>
    (o.1.pc == some 0x8dbf4) && (get o.1 1 == .lit 0x10e4f4) &&
    (o.1.mem == .mvar 0) && (get o.1 23 == .var 23) && (get o.1 20 == .var 20) &&
    PackDot.carried.all (fun r => get o.1 r.val == .var r.val)) = true := by decide +kernel

private theorem oddEffects : OddArgs.outcomes.all (fun o =>
    (o.1.pc == some 0x8dbf4) && (get o.1 1 == .lit 0x10e480) &&
    (norm o.1.mem == norm (.st 1 (.mvar 0) (.rop .sub (.var 23) (.lit 1)) finishByte)) && (get o.1 23 == .var 23) && (get o.1 20 == .var 20) &&
    PackDot.carried.all (fun r => get o.1 r.val == .var r.val)) = true := by
  decide +kernel

def evenPost (s u : State) : Prop :=
  u.pc = 0x8dbf4 ∧ u.reg 1 = 0x10e4f4 ∧ u.exit = none ∧ u.mem = s.mem ∧ u.reg 23 = s.reg 23 ∧ u.reg 20 = s.reg 20 ∧
  ∀ r ∈ PackDot.carried, u.reg r = s.reg r

def oddPost (s u : State) : Prop :=
  u.pc = 0x8dbf4 ∧ u.reg 1 = 0x10e480 ∧ u.exit = none ∧
  u.mem = Machine.writeLE s.mem (s.reg 23 - 1#64)
    (evalR .min (evalR .max (evalRW .addw (s.reg 10) (s.reg 25)) (s.reg 27)) (s.reg 9)).toNat 1 ∧ u.reg 23 = s.reg 23 ∧ u.reg 20 = s.reg 20 ∧
  ∀ r ∈ PackDot.carried, u.reg r = s.reg r

/-- The returned dot accumulator reaches the even requant call with no
intervening store. -/
theorem even_requant {s : State} (pc : s.pc = 0x10e4b8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) : Prefix s (evenPost s) := by
  intro n sf run
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s EvenArgs.entry pc live trivial
  obtain ⟨u, m, post, took, tail, progress⟩ := applyPlan (Post := evenPost s)
    EvenArgs.linked EvenArgs.accepted rep link
    (by simp [EvenArgs.seed, factsPath, Path.Holds]) run (by
      intro o member _ u hu
      have pins := List.all_eq_true.mp evenEffects o member
      simp only [Bool.and_eq_true, beq_iff_eq] at pins
      obtain ⟨pins, regs⟩ := pins
      have memory := hu.2.2.2.2.1
      rw [pins.1.1.2] at memory
      have returnPin := hu.2.2.1 1 (by decide)
      rw [pins.1.1.1.2] at returnPin
      have output := hu.2.2.1 23 (by decide)
      rw [pins.1.2] at output
      have pixels := hu.2.2.1 20 (by decide)
      rw [pins.2] at pixels
      refine ⟨pc_of_output hu pins.1.1.1.1, returnPin, hu.2.1, memory, output, pixels, ?_⟩
      intro r member
      have pin := beq_iff_eq.mp (List.all_eq_true.mp regs r member)
      have hw := hu.2.2.1 r.val r.isLt
      rw [pin] at hw
      change Rel.regN u r.val = Gen.regN (M := mach cRcF) s r.val at hw
      unfold Gen.regN at hw
      simp only [ite_eq_left r.isLt] at hw
      change Rel.regN u r.val = Rel.regN s r.val at hw
      simpa only [Rel.regN, r.isLt, dite_true] using hw)
  exact ⟨u, m, post, took, progress, tail⟩

/-- The linked path from the even requant return writes exactly the
even output byte and reaches the odd requant call. -/
theorem odd_requant {s : State} (pc : s.pc = 0x10e4f4) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) : Prefix s (oddPost s) := by
  intro n sf run
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s OddArgs.entry pc live trivial
  obtain ⟨u, m, post, took, tail, progress⟩ := applyPlan (Post := oddPost s)
    OddArgs.linked OddArgs.accepted rep link
    (by simp [OddArgs.seed, factsPath, Path.Holds]) run (by
      intro o member _ u hu
      have pins := List.all_eq_true.mp oddEffects o member
      simp only [Bool.and_eq_true, beq_iff_eq] at pins
      obtain ⟨pins, regs⟩ := pins
      let ρ := Gen.entryEnv (M := mach cRcF) s
      have eq := congrArg (Tm.M ρ) pins.1.1.2
      rw [show (norm o.1.mem).M ρ = o.1.mem.M ρ from congrArg V.M (norm_eval ρ _),
        show (norm (.st 1 (.mvar 0) (.rop .sub (.var 23) (.lit 1)) finishByte)).M ρ =
          (Tm.st 1 (.mvar 0) (.rop .sub (.var 23) (.lit 1)) finishByte).M ρ from
          congrArg V.M (norm_eval ρ _)] at eq
      have returnPin := hu.2.2.1 1 (by decide)
      rw [pins.1.1.1.2] at returnPin
      have output := hu.2.2.1 23 (by decide)
      rw [pins.1.2] at output
      have pixels := hu.2.2.1 20 (by decide)
      rw [pins.2] at pixels
      refine ⟨pc_of_output hu pins.1.1.1.1, returnPin, hu.2.1, hu.2.2.2.2.1.trans eq, output, pixels, ?_⟩
      intro r member
      have pin := beq_iff_eq.mp (List.all_eq_true.mp regs r member)
      have hw := hu.2.2.1 r.val r.isLt
      rw [pin] at hw
      change Rel.regN u r.val = Gen.regN (M := mach cRcF) s r.val at hw
      unfold Gen.regN at hw
      simp only [ite_eq_left r.isLt] at hw
      change Rel.regN u r.val = Rel.regN s r.val at hw
      simpa only [Rel.regN, r.isLt, dite_true] using hw)
  exact ⟨u, m, post, took, progress, tail⟩


def RequantPost (s u : State) : Prop :=
  u.pc = s.reg 1 ∧ u.exit = none ∧ u.mem = s.mem ∧
    ∀ i, i < 32 → Rel.regN u i = match Person.RqContract.callR0.outs.lookup i with
      | some k => Person.RqContract.u k (s.reg 10) (s.reg 11) (s.reg 12)
      | none => Rel.regN s i

/-- Use the existing actual-image candidate requant contract at its real
entry. Register 23 and all memory are preserved on both calls. -/
theorem requant_return {s : State} (pc : s.pc = 0x8dbf4) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) : Prefix s (RequantPost s) := by
  have sem := Person.Fast.PairCellRightSegment.calls Person.RqContract.callR0 (by
    change Person.RqContract.callR0 ∈ [Person.RqContract.callR0]
    exact List.mem_singleton_self _)
  obtain ⟨Pre, admit, _, runs⟩ := sem
  intro n finish run
  have pre : Pre (s.reg 10) (s.reg 11) (s.reg 12) :=
    admit (Gen.entryEnv (M := mach cRcF) s) (.var 10) (.var 11) (.var 12) rfl
  obtain ⟨u, m, tail, shorter, path, returned, alive, regs, _, mem, _⟩ :=
    runs s finish n pc live link pre run
  exact ⟨u, m, ⟨returned, alive, mem, regs⟩, path, shorter, tail⟩

private theorem requant_reg23 {s u : State} (h : RequantPost s u) : u.reg 23 = s.reg 23 := by
  exact h.2.2.2 23 (by decide)

private theorem requant_reg20 {s u : State} (h : RequantPost s u) : u.reg 20 = s.reg 20 := by
  exact h.2.2.2 20 (by decide)

def PairFinished (s u : State) : Prop :=
  ((u.pc = 0x10e4a4 ∨ u.pc = 0x10e3b4) ∧ u.reg 20 = s.reg 20 - 1#64) ∧
  ∀ x, x ≠ s.reg 23 - 1#64 → x ≠ s.reg 23 → u.mem x = s.mem x

private theorem finish_byte_outside {m : Word → Byte} {a x : Word} {v : Nat}
    (outside : x ≠ a) : Machine.writeLE m a v 1 x = m x := by
  apply Machine.writeLE_other
  bv_omega

private theorem requant_carried {s u : State} (h : RequantPost s u)
    (r : Reg) (member : r ∈ PackDot.carried) : u.reg r = s.reg r := by
  have absent := List.all_eq_true.mp
    (show PackDot.carried.all (fun r => (Person.RqContract.callR0.outs.lookup r.val).isNone) =
      true by decide +kernel) r member
  have pin := h.2.2.2 r.val r.isLt
  cases found : Person.RqContract.callR0.outs.lookup r.val with
  | none =>
    rw [found] at pin
    simpa only [Rel.regN, r.isLt, dite_true] using pin
  | some _ => simp [found] at absent

private theorem advance_transport {s d u : State}
    (regs : Advance.Registers d u) (output : d.reg 23 = s.reg 23)
    (kept : ∀ r ∈ PackDot.carried, d.reg r = s.reg r) :
    Advance.Registers s u := by
  refine ⟨?_, ?_, ?_, regs.2.2.2⟩
  · intro r member
    have bound := of_decide_eq_true (List.all_eq_true.mp
      (show Advance.unchanged.all (fun i => decide (i < 32)) = true by decide) r member)
    let i : Reg := ⟨r, bound⟩
    have member' : i ∈ PackDot.carried := by
      have h := List.all_eq_true.mp
        (show Advance.unchanged.all (fun j =>
          PackDot.carried.any (fun i => i.val == j)) = true by decide +kernel) r member
      obtain ⟨j, hj, eq⟩ := List.any_eq_true.mp h
      have same : i = j := Fin.ext (beq_iff_eq.mp eq).symm
      exact same.symm ▸ hj
    exact (regs.1 r member).trans (by simpa only [Rel.regN, bound, dite_true] using kept i member')
  · rw [regs.2.1, kept 21 (by decide), kept 26 (by decide)]
  · rw [regs.2.2.1, output, kept 2 (by decide)]

/-- Starting at the actual dot return, consume both existing requant
contracts and the two lane stores. This is one repeated pair visit's
suffix along the same counted run. -/
theorem finish_pair_progress {s : State} (pc : s.pc = 0x10e4b8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix s (fun u => PairFinished s u ∧ Advance.Registers s u) := by
  intro n finish run
  obtain ⟨a, nA, ⟨pcA, linkA, liveA, memA, outA, pixelsA, regsA⟩, pathA, ltA, tailA⟩ :=
    even_requant pc live link run
  obtain ⟨b, nB, postB, pathB, ltB, tailB⟩ :=
    requant_return pcA liveA (linkA.symm ▸ (by decide : aligned (0x10e4f4 : Word) 4)) tailA
  have outB := (requant_reg23 postB).trans outA
  have raB : b.reg 1 = a.reg 1 := postB.2.2.2 1 (by decide)
  obtain ⟨c, nC, ⟨pcC, linkC, liveC, memC, outC, pixelsC, regsC⟩, pathC, ltC, tailC⟩ :=
    odd_requant (postB.1.trans linkA) postB.2.1
      ((raB.trans linkA).symm ▸ (by decide : aligned (0x10e4f4 : Word) 4)) tailB
  obtain ⟨d, nD, postD, pathD, ltD, tailD⟩ :=
    requant_return pcC liveC (linkC.symm ▸ (by decide : aligned (0x10e480 : Word) 4)) tailC
  have outD := (requant_reg23 postD).trans (outC.trans outB)
  have raD : d.reg 1 = c.reg 1 := postD.2.2.2 1 (by decide)
  obtain ⟨u, m, ⟨pcU, pixelsU, memU, regsU⟩, took, tail, less⟩ :=
    Advance.writes_odd_byte (postD.1.trans linkC) postD.2.1
      ((raD.trans linkC).symm ▸ (by decide : aligned (0x10e480 : Word) 4)) tailD
  have pixelsD := (requant_reg20 postD).trans
    (pixelsC.trans ((requant_reg20 postB).trans pixelsA))
  rw [pixelsD] at pixelsU
  have regsD : ∀ r ∈ PackDot.carried, d.reg r = s.reg r := by
    intro r member
    exact (requant_carried postD r member).trans ((regsC r member).trans
      ((requant_carried postB r member).trans (regsA r member)))
  refine ⟨u, m, ⟨⟨⟨pcU, pixelsU⟩, ?_⟩, advance_transport regsU outD regsD⟩, pathA.trans (pathB.trans (pathC.trans (pathD.trans took))), by omega, tail⟩
  intro x even odd
  rw [memU, outD, finish_byte_outside odd, postD.2.2.1, memC, outB,
    finish_byte_outside even, postB.2.2.1, memA]

theorem finish_pair {s : State} (pc : s.pc = 0x10e4b8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) : Prefix s (PairFinished s) := by
  intro n finish run
  obtain ⟨u, m, post, steps, less, tail⟩ := finish_pair_progress pc live link run
  exact ⟨u, m, post.1, steps, less, tail⟩

#print axioms requant_return
/-- Consume the dot and both output lanes of one actual repeated visit.
The only memory changes are the two consecutive output bytes. -/
theorem pair_progress_from_head {s : State} {chunks : Nat}
    (pc : s.pc = 0x10e4a4) (live : s.exit = none) (ra : aligned (s.reg 1) 4)
    (sp : aligned (s.reg 2) 16) (positive : 0 < chunks) (bound : chunks < 2 ^ 32)
    (count : loadVal .ld s.mem (s.reg 2 + 112) = BitVec.ofNat 64 chunks) :
    Prefix s (fun u => PairFinished s u ∧ Advance.Registers s u) := by
  intro n finish run
  obtain ⟨d, m, ⟨dotPc, dotLive, dotLink, dotMem, dotOut, dotPixels, _, dotRegs⟩, dotSteps, dotShorter, afterDot⟩ :=
    PackDot.dot_at_return pc live ra sp positive bound count run
  obtain ⟨u, k, ⟨⟨⟨atNext, pixels⟩, frame⟩, regs⟩, cells, progress, tail⟩ :=
    finish_pair_progress dotPc dotLive (dotLink.symm ▸ (by decide : aligned (0x10e4b8 : Word) 4)) afterDot
  rw [dotPixels] at pixels
  refine ⟨u, k, ⟨⟨⟨atNext, pixels⟩, ?_⟩, advance_transport regs dotOut dotRegs⟩, dotSteps.trans cells, Nat.lt_trans progress dotShorter, tail⟩
  intro x even odd
  exact (frame x (dotOut.symm ▸ even) (dotOut.symm ▸ odd)).trans (congrFun dotMem x)

theorem pair_from_head {s : State} {chunks : Nat}
    (pc : s.pc = 0x10e4a4) (live : s.exit = none) (ra : aligned (s.reg 1) 4)
    (sp : aligned (s.reg 2) 16) (positive : 0 < chunks) (bound : chunks < 2 ^ 32)
    (count : loadVal .ld s.mem (s.reg 2 + 112) = BitVec.ofNat 64 chunks) :
    Prefix s (PairFinished s) := by
  intro n finish run
  obtain ⟨u, m, post, steps, less, tail⟩ :=
    pair_progress_from_head pc live ra sp positive bound count run
  exact ⟨u, m, post.1, steps, less, tail⟩

#print axioms pair_progress_from_head
#print axioms pair_from_head
#print axioms finish_pair

#print axioms even_requant
#print axioms odd_requant
end Person.Fast.RightCellReplay
