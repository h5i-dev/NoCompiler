import Person.Requant.Contract
import Person.Requant.Region

/-!
# The fast requant under the original's contract

The candidate (`codeR`) executed symbolically once (`runR`). Its a0 is the original's function
`uL 0` wherever the precondition holds (`rq_eq`): from the existing region equivalence
(`Person.RqFastL4.region_equiv`) at an entry state built from the three arguments, with the two
runs read through the contracts. So a call of either requant gives a0 = `uf 0 a0 a1 a2`.
-/
namespace Person.RqContract
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen

def runR : Option Side :=
  summ NoCompiler.ISA.RV64.Rel.Lowered.isa Person.RqFastL4.codeR DL (fun op m a => .ld op m a) none 200 (CallC.entry 0x8dbf4)

def tR : Side := runR.getD (CallC.entry 0)

/-- The candidate's result registers: `100 + r` for register `r`. -/
def uR (k : Nat) (a b x : Word) : Word := (tR.regs (k - 100)).W (envA a b x)

/-- The functions of the two contracts: the original's below 6, the candidate's from 100. -/
def u (k : Nat) (a b x : Word) : Word := if k < 6 then uL k a b x else uR k a b x

/-- The candidate's own contract: its writes as its own functions, no precondition. -/
def callR0 : CallC where
  e := 0x8dbf4
  args := (10, 11, 12)
  pre _ _ _ := .blit true
  outs := [(10, 110), (12, 112), (13, 113), (14, 114), (15, 115), (16, 116), (17, 117)]
  retB w := decide (w.toNat % 4 = 0)

theorem runR_some : runR.isSome = true := by native_decide
theorem runR_eq : runR = some tR := by
  have h0 := runR_some
  unfold tR; revert h0; cases runR with
  | none => intro h; cases h
  | some t => intro _; rfl
theorem tR_pc : tR.pc = none := by native_decide
theorem tR_mem : tR.mem = .mvar 0 := by native_decide
theorem tR_keep : ∀ r, r < 32 → callR0.outs.lookup r = none → tR.regs r = .var r := by
  have : (List.range 32).all (fun r => callR0.outs.lookup r != none || tR.regs r == .var r) = true := by
    native_decide
  intro r hr hk
  have := List.all_eq_true.1 this r (List.mem_range.2 hr)
  simp only [hk, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  exact this
theorem tR_pure : [10, 12, 13, 14, 15, 16, 17].all (fun r => (tR.regs r).pure' &&
    (tR.regs r).vars.all (fun i => i == 10 || i == 11 || i == 12)) = true := by
  native_decide

theorem rqR0_sem : CallC.Sem (NoCompiler.ISA.RV64.Rel.Lowered.machU u) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra Person.RqFastL4.codeR DL callR0 := by
  refine CallC.sem_of_summ (NoCompiler.ISA.RV64.Rel.Lowered.symU u) rfl (fun _ => rfl) (fun _ _ _ => trivial)
    (fuel := 200) runR_eq (fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun w h => by simp only [callR0, decide_eq_true_eq] at h; exact h) tR_pc tR_mem tR_keep ?_
  intro r k hr hk ρ _ _
  have hlk : (List.range 32).all (fun r => match callR0.outs.lookup r with
      | some k => decide (r ∈ [10, 12, 13, 14, 15, 16, 17]) && k == 100 + r | none => true) = true := by
    decide
  have hk' := List.all_eq_true.1 hlk r (List.mem_range.2 hr)
  rw [hk] at hk'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk'
  obtain ⟨hr7, hrk⟩ := hk'
  subst hrk
  have hp := List.all_eq_true.1 tR_pure r hr7
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  show (tR.regs r).W ρ = u (100 + r) (ρ.w 10) (ρ.w 11) (ρ.w 12)
  simp only [u, show ¬ (100 + r < 6) by omega, if_false, uR, show 100 + r - 100 = r by omega]
  unfold Tm.W
  rw [Tm.eval_congr_pure _ hp.1 (fun i hi => ?_)]
  have := hp.2 i (Tm.occ_vars hi)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with (rfl | rfl) | rfl <;> simp [envA]

end Person.RqContract
