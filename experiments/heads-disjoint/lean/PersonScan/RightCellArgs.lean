import Person.Fast.RightCellReplay
open NoCompiler.ISA.RV64

/-! The requant arguments at the two right-lane calls, read off the existing
replay outcomes of `EvenArgs` / `OddArgs` (term pins, `decide +kernel`; no search). -/
namespace Person.Fast.RightCellReplay
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open PersonFullUse PersonEndpointUse
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)

def lane0T : Tm := .rop .sra (.rop .sll (.var 10) (.lit 40)) (.lit 40)
def multET : Tm := .ld .lw (.mvar 0)
  (.rop .add (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 120))) (.lit 0))
def shiftET : Tm := .ld .lw (.mvar 0) (.rop .add (.var 18) (.lit 0))
def biasET : Tm := .ld .lw (.mvar 0)
  (.rop .add (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 104))) (.lit 0))
def carryT : Tm := .rop .srl (.rop .sub (.var 10) lane0T) (.lit 24)
def zeroBiasT : Tm := .br .beq (.var 24) (.lit 0)

def hasFact (P : Path) (t : Tm) (b : Bool) : Bool :=
  P.any (fun q => norm q.1 == norm t && q.2 == b)

theorem evenPins : EvenArgs.outcomes.all (fun o =>
    norm (get o.1 11) == norm multET && norm (get o.1 12) == norm shiftET &&
    norm (get o.1 8) == norm carryT &&
    ((hasFact o.2 zeroBiasT true && norm (get o.1 10) == norm lane0T) ||
     (hasFact o.2 zeroBiasT false && norm (get o.1 10) == norm (.rwop .addw biasET lane0T)))) =
    true := by decide +kernel

def oddMemT : Tm := .st 1 (.mvar 0) (.rop .sub (.var 23) (.lit 1))
  (.rop .min (.rop .max (.rwop .addw (.var 10) (.var 25)) (.var 27)) (.var 9))
def multOT : Tm := .ld .lw oddMemT (.rop .add (.var 22) (.lit 0))
def shiftOT : Tm := .ld .lw oddMemT (.rop .add (.var 19) (.lit 0))
def biasOT : Tm := .ld .lw oddMemT
  (.rop .add (.ld .ld oddMemT (.rop .add (.var 2) (.lit 96))) (.lit 0))

theorem oddPins : OddArgs.outcomes.all (fun o =>
    norm (get o.1 11) == norm multOT && norm (get o.1 12) == norm shiftOT &&
    ((hasFact o.2 zeroBiasT true && norm (get o.1 10) == norm (.rwop .addw (.var 8) (.lit 0))) ||
     (hasFact o.2 zeroBiasT false &&
       norm (get o.1 10) == norm (.rwop .addw (.rwop .addw biasOT (.var 8)) (.lit 0))))) =
    true := by decide +kernel

abbrev envOf (s : State) : Env := Gen.entryEnv (M := mach cRcF) s

/-- The even call's arguments (and the odd lane carried in `s0`), as terms over the dot return. -/
def EvenVals (s u : State) : Prop :=
  u.reg 11 = multET.W (envOf s) ∧ u.reg 12 = shiftET.W (envOf s) ∧ u.reg 8 = carryT.W (envOf s) ∧
  ((zeroBiasT.B (envOf s) = true ∧ u.reg 10 = lane0T.W (envOf s)) ∨
   (zeroBiasT.B (envOf s) = false ∧ u.reg 10 = (Tm.rwop .addw biasET lane0T).W (envOf s)))

def OddVals (s u : State) : Prop :=
  u.reg 11 = multOT.W (envOf s) ∧ u.reg 12 = shiftOT.W (envOf s) ∧
  ((zeroBiasT.B (envOf s) = true ∧ u.reg 10 = (Tm.rwop .addw (.var 8) (.lit 0)).W (envOf s)) ∨
   (zeroBiasT.B (envOf s) = false ∧
     u.reg 10 = (Tm.rwop .addw (.rwop .addw biasOT (.var 8)) (.lit 0)).W (envOf s)))

private theorem fact_of {P : Path} {ρ : Env} {t : Tm} {b : Bool} (h : P.Holds ρ)
    (hf : hasFact P t b = true) : t.B ρ = b := by
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hf
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  have hq' := h q hq
  rw [← e.2, ← hq']
  have h1 := congrArg (Tm.B ρ) e.1
  simp only [Tm.B, norm_eval] at h1
  exact h1.symm

private theorem reg_pin {o : Side × Path} {u : State} {s : State} {r : Nat} (hr : r < 32) {t : Tm}
    (hu : Rep (mach cRcF) 1 (envOf s) o.1 u) (pin : norm (get o.1 r) = norm t) :
    Rel.regN u r = t.W (envOf s) := by
  have hw := hu.2.2.1 r hr
  have term := congrArg (Tm.W (envOf s)) pin
  rw [norm_W, norm_W] at term
  exact hw.trans term

private theorem regN_eq {u : State} {r : Nat} (hr : r < 32) : Rel.regN u r = u.reg ⟨r, hr⟩ := by
  simp [Rel.regN, hr]

private theorem evenEffects' : EvenArgs.outcomes.all (fun o =>
    (o.1.pc == some 0x8dbf4) && (get o.1 1 == .lit 0x10e4f4) &&
    (o.1.mem == .mvar 0) && (get o.1 23 == .var 23) && (get o.1 20 == .var 20) &&
    PackDot.carried.all (fun r => get o.1 r.val == .var r.val)) = true := by decide +kernel

private def finishByteT : Tm :=
  .rop .min (.rop .max (.rwop .addw (.var 10) (.var 25)) (.var 27)) (.var 9)

private theorem oddEffects' : OddArgs.outcomes.all (fun o =>
    (o.1.pc == some 0x8dbf4) && (get o.1 1 == .lit 0x10e480) &&
    (norm o.1.mem == norm (.st 1 (.mvar 0) (.rop .sub (.var 23) (.lit 1)) finishByteT)) &&
    (get o.1 23 == .var 23) && (get o.1 20 == .var 20) &&
    PackDot.carried.all (fun r => get o.1 r.val == .var r.val)) = true := by
  decide +kernel

theorem even_args {s : State} (pc : s.pc = 0x10e4b8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) : Prefix s (fun u => evenPost s u ∧ EvenVals s u) := by
  intro n sf run
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s EvenArgs.entry pc live trivial
  obtain ⟨u, m, post, took, tail, progress⟩ := applyPlan (Post := fun u => evenPost s u ∧ EvenVals s u)
    EvenArgs.linked EvenArgs.accepted rep link
    (by simp [EvenArgs.seed, factsPath, Path.Holds]) run (by
      intro o member holds u hu
      have pins := List.all_eq_true.mp evenEffects' o member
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
      have vals := List.all_eq_true.mp evenPins o member
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at vals
      obtain ⟨⟨⟨v11, v12⟩, v8⟩, v10⟩ := vals
      refine ⟨⟨pc_of_output hu pins.1.1.1.1, returnPin, hu.2.1, memory, output, pixels, ?_⟩,
        (regN_eq (by decide)).symm.trans (reg_pin (by decide) hu v11),
        (regN_eq (by decide)).symm.trans (reg_pin (by decide) hu v12),
        (regN_eq (by decide)).symm.trans (reg_pin (by decide) hu v8), ?_⟩
      · intro r member
        have pin := beq_iff_eq.mp (List.all_eq_true.mp regs r member)
        have hw := hu.2.2.1 r.val r.isLt
        rw [pin] at hw
        change Rel.regN u r.val = Gen.regN (M := mach cRcF) s r.val at hw
        unfold Gen.regN at hw
        simp only [ite_eq_left r.isLt] at hw
        change Rel.regN u r.val = Rel.regN s r.val at hw
        simpa only [Rel.regN, r.isLt, dite_true] using hw
      · rcases v10 with ⟨f, e⟩ | ⟨f, e⟩
        · exact .inl ⟨fact_of holds f, (regN_eq (by decide)).symm.trans (reg_pin (by decide) hu e)⟩
        · exact .inr ⟨fact_of holds f, (regN_eq (by decide)).symm.trans (reg_pin (by decide) hu e)⟩)
  exact ⟨u, m, post, took, progress, tail⟩

theorem odd_args {s : State} (pc : s.pc = 0x10e4f4) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) : Prefix s (fun u => oddPost s u ∧ OddVals s u) := by
  intro n sf run
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s OddArgs.entry pc live trivial
  obtain ⟨u, m, post, took, tail, progress⟩ := applyPlan (Post := fun u => oddPost s u ∧ OddVals s u)
    OddArgs.linked OddArgs.accepted rep link
    (by simp [OddArgs.seed, factsPath, Path.Holds]) run (by
      intro o member holds u hu
      have pins := List.all_eq_true.mp oddEffects' o member
      simp only [Bool.and_eq_true, beq_iff_eq] at pins
      obtain ⟨pins, regs⟩ := pins
      let ρ := Gen.entryEnv (M := mach cRcF) s
      have eq := congrArg (Tm.M ρ) pins.1.1.2
      rw [show (norm o.1.mem).M ρ = o.1.mem.M ρ from congrArg V.M (norm_eval ρ _),
        show (norm (.st 1 (.mvar 0) (.rop .sub (.var 23) (.lit 1)) finishByteT)).M ρ =
          (Tm.st 1 (.mvar 0) (.rop .sub (.var 23) (.lit 1)) finishByteT).M ρ from
          congrArg V.M (norm_eval ρ _)] at eq
      have returnPin := hu.2.2.1 1 (by decide)
      rw [pins.1.1.1.2] at returnPin
      have output := hu.2.2.1 23 (by decide)
      rw [pins.1.2] at output
      have pixels := hu.2.2.1 20 (by decide)
      rw [pins.2] at pixels
      have vals := List.all_eq_true.mp oddPins o member
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at vals
      obtain ⟨⟨v11, v12⟩, v10⟩ := vals
      refine ⟨⟨pc_of_output hu pins.1.1.1.1, returnPin, hu.2.1, hu.2.2.2.2.1.trans eq, output,
        pixels, ?_⟩,
        (regN_eq (by decide)).symm.trans (reg_pin (by decide) hu v11),
        (regN_eq (by decide)).symm.trans (reg_pin (by decide) hu v12), ?_⟩
      · intro r member
        have pin := beq_iff_eq.mp (List.all_eq_true.mp regs r member)
        have hw := hu.2.2.1 r.val r.isLt
        rw [pin] at hw
        change Rel.regN u r.val = Gen.regN (M := mach cRcF) s r.val at hw
        unfold Gen.regN at hw
        simp only [ite_eq_left r.isLt] at hw
        change Rel.regN u r.val = Rel.regN s r.val at hw
        simpa only [Rel.regN, r.isLt, dite_true] using hw
      · rcases v10 with ⟨f, e⟩ | ⟨f, e⟩
        · exact .inl ⟨fact_of holds f, (regN_eq (by decide)).symm.trans (reg_pin (by decide) hu e)⟩
        · exact .inr ⟨fact_of holds f, (regN_eq (by decide)).symm.trans (reg_pin (by decide) hu e)⟩)
  exact ⟨u, m, post, took, progress, tail⟩

end Person.Fast.RightCellReplay
