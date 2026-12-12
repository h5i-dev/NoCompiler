import NoCompiler.ISA.RV64.Rel.LoweredU
import Person.Requant.Defs
import NoCompiler.Rel.Symbolic.Pure

/-!
# requant as a call contract

The original requant (`codeL`, 0x8dbf4) executed symbolically once, from its entry to its return
(`Gen.summ … none`). The result registers are functions of the three arguments a0, a1, a2 only;
`uL k` reads the one of register `10 + k`. `rqL_sem` is the contract `callL` for the machine whose
uninterpreted functions are `uL` (`NoCompiler.ISA.RV64.Rel.Lowered.machU uL`): a call of 0x8dbf4 is one step, a0–a5 set
to `uf k a0 a1 a2`. The code is never executed again at a call.
-/
namespace Person.RqContract
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen

/-- requant's bytes. -/
def DL : Dom := [(0x8dbf4, 140)]

/-- requant from its entry to its return, once. -/
def runL : Option Side :=
  summ NoCompiler.ISA.RV64.Rel.Lowered.isa Person.RqFastL4.codeL DL (fun op m a => .ld op m a) none 200 (CallC.entry 0x8dbf4)

def tL : Side := runL.getD (CallC.entry 0)

/-- The environment of three argument words. -/
def envA (a b x : Word) : Env :=
  ⟨fun r => if r = 10 then a else if r = 11 then b else if r = 12 then x else 0,
    fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => 0⟩

/-- The functions the original's result registers compute: `k` for register `10 + k`. -/
def uL (k : Nat) (a b x : Word) : Word := (tL.regs (10 + k)).W (envA a b x)

/-- The contract: a0–a5 are requant's functions of a0, a1, a2; no precondition. -/
def callL : CallC where
  e := 0x8dbf4
  args := (10, 11, 12)
  pre _ _ _ := .blit true
  outs := [(10, 0), (11, 1), (12, 2), (13, 3), (14, 4), (15, 5)]
  retB w := decide (w.toNat % 4 = 0)

theorem runL_some : runL.isSome = true := by native_decide
theorem runL_eq : runL = some tL := by
  have h0 := runL_some
  unfold tL; revert h0; cases runL with
  | none => intro h; cases h
  | some t => intro _; rfl
theorem tL_pc : tL.pc = none := by native_decide
theorem tL_mem : tL.mem = .mvar 0 := by native_decide
theorem tL_keep : ∀ r, r < 32 → callL.outs.lookup r = none → tL.regs r = .var r := by
  have : (List.range 32).all (fun r => callL.outs.lookup r != none || tL.regs r == .var r) = true := by
    native_decide
  intro r hr hk
  have := List.all_eq_true.1 this r (List.mem_range.2 hr)
  simp only [hk, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  exact this
/-- Each result register is pure and reads only a0, a1, a2. -/
theorem tL_pure : (List.range 6).all (fun k => (tL.regs (10 + k)).pure' &&
    (tL.regs (10 + k)).vars.all (fun i => i == 10 || i == 11 || i == 12)) = true := by
  native_decide

theorem rqL_sem (u : Nat → Word → Word → Word → Word) (hu : ∀ k, k < 6 → u k = uL k) :
    CallC.Sem (NoCompiler.ISA.RV64.Rel.Lowered.machU u) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra Person.RqFastL4.codeL DL callL := by
  refine CallC.sem_of_summ (NoCompiler.ISA.RV64.Rel.Lowered.symU u) rfl (fun _ => rfl) (fun _ _ _ => trivial)
    (fuel := 200) runL_eq (fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun w h => by simp only [callL, decide_eq_true_eq] at h; exact h) tL_pc tL_mem tL_keep ?_
  intro r k hr hk ρ _ _
  have hlk : (List.range 32).all (fun r => match callL.outs.lookup r with
      | some k => decide (k < 6) && r == 10 + k | none => true) = true := by decide
  have hk' := List.all_eq_true.1 hlk r (List.mem_range.2 hr)
  rw [hk] at hk'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk'
  obtain ⟨hk6, hrk⟩ := hk'
  subst hrk
  have hp := List.all_eq_true.1 tL_pure k (List.mem_range.2 hk6)
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  show (tL.regs (10 + k)).W ρ = u k (ρ.w 10) (ρ.w 11) (ρ.w 12)
  rw [hu k hk6]
  show (tL.regs (10 + k)).W ρ = (tL.regs (10 + k)).W (envA (ρ.w 10) (ρ.w 11) (ρ.w 12))
  unfold Tm.W
  rw [Tm.eval_congr_pure _ hp.1 (fun i hi => ?_)]
  have := hp.2 i (Tm.occ_vars hi)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with (rfl | rfl) | rfl <;> simp [envA]

end Person.RqContract
