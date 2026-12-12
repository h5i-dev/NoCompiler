import Person.Requant.Equal
import NoCompiler.Rel.Checker.Gen.Retarget
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# One contract for both requants

`callR`: the fast requant's contract with a0 as the original's function `uf 0`, where requant's
precondition holds (`preT`: a0, a1 int32, a2 in [-31, 31]). Retargeted (`CallC.sem_retarget`) from
the fast requant's own contract (`rqR0_sem`) with the equality `rq_eq`. The original's contract
(`rqL_sem`) has a0 = `uf 0` with no precondition, so at the two conv sides a call of requant leaves
the same term in a0 once the candidate's call site shows `preT`.
-/
namespace Person.RqContract
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen

/-- Boolean conjunction of two conditions. -/
def andT (p q : Tm) : Tm := .ite p q (.blit false)

/-- `t` is a signed 32-bit value. -/
def int32T (t : Tm) : Tm :=
  andT (.br .bge t (.lit (BitVec.ofInt 64 (-2147483648)))) (.br .blt t (.lit 2147483648))

/-- requant's precondition on its argument terms. -/
def preT (a b x : Tm) : Tm :=
  andT (int32T a) (andT (int32T b)
    (andT (.br .bge x (.lit (BitVec.ofInt 64 (-31)))) (.br .bge (.lit 31) x)))

theorem preT_iff (ρ : Env) (a b x : Tm) :
    (preT a b x).B ρ = true ↔ PreW (a.W ρ) (b.W ρ) (x.W ρ) := by
  have both (p q : Tm) : (andT p q).B ρ = true ↔ p.B ρ = true ∧ q.B ρ = true := by
    change (if p.B ρ then q.eval ρ else V.b false).B = true ↔ _
    cases p.B ρ <;> simp
  simp only [preT, int32T, both]
  simp only [Tm.B, Tm.eval, V.B, evalBr, BitVec.slt_eq_decide, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, V.W, Tm.eval_W, Int.not_lt]
  constructor
  · rintro ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, hx₁, hx₂⟩
    exact ⟨ha₁, ha₂, hb₁, hb₂, hx₁, hx₂⟩
  · rintro ⟨ha₁, ha₂, hb₁, hb₂, hx₁, hx₂⟩
    exact ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, hx₁, hx₂⟩

theorem preT_sound (ρ : Env) (a b x : Tm) (h : (preT a b x).B ρ = true) :
    PreW (a.W ρ) (b.W ρ) (x.W ρ) :=
  (preT_iff ρ a b x).mp h

/-- The fast requant's contract on the original's function for a0. -/
def callR : CallC where
  e := 0x8dbf4
  args := (10, 11, 12)
  pre := preT
  outs := [(10, 0), (12, 112), (13, 113), (14, 114), (15, 115), (16, 116), (17, 117)]
  retB w := decide (w.toNat % 4 = 0)

theorem rqR_sem : CallC.Sem (NoCompiler.ISA.RV64.Rel.Lowered.machU u) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra Person.RqFastL4.codeR DL callR := by
  refine CallC.sem_retarget rqR0_sem (fun _ _ _ _ => rfl) rfl rfl (fun _ h => h) PreW
    (fun ρ a b x h => preT_sound ρ a b x h) ?_ ?_
  · have : (List.range 32).all (fun r => callR.outs.lookup r != none || callR0.outs.lookup r == none) =
        true := by decide
    intro r hr h
    have := List.all_eq_true.1 this r (List.mem_range.2 hr)
    simp only [h, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
    exact this
  · have : (List.range 32).all (fun r => match callR.outs.lookup r with
        | some k' => (r == 10 && k' == 0 && callR0.outs.lookup r == some 110) ||
            callR0.outs.lookup r == some k'
        | none => true) = true := by decide
    intro r k' hr h
    have := List.all_eq_true.1 this r (List.mem_range.2 hr)
    rw [h] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨⟨rfl, rfl⟩, h110⟩ | h'
    · refine ⟨110, h110, fun a b x hp => ?_⟩
      show u 110 a b x = u 0 a b x
      simp only [u, show ¬ (110 < 6) by decide, show 0 < 6 by decide, ite_true, ite_false]
      exact rq_eq (fun _ => ⟨fun _ _ => True, fun _ _ _ _ _ => trivial, fun _ _ => False⟩) hp
    · exact ⟨k', h', fun _ _ _ _ => rfl⟩

open Person.RqFastL4 (fnL fnR codeR) in
/-- The accepted typed signature supplies a terminating run for the fast requant,
    and the call contract identifies its live return state. -/
theorem rqR_returns (T : Typed.TokEnv) {s : State}
    (entry : Entry DL callR.e s) (args : PreW (s.reg 10) (s.reg 11) (s.reg 12)) :
    ∃ t, Core.Steps ((NoCompiler.ISA.RV64.Rel.Lowered.machU u).step codeR) ((NoCompiler.ISA.RV64.Rel.Lowered.machU u).inD DL) s t ∧
      t.pc = s.reg 1 ∧ t.exit = none := by
  have domain : [(fnR.entry, 4 * fnR.size)] = DL := by decide
  have sameSignature : fnR.sig = fnL.sig := by decide
  have hm : ISA.RV64.Typed.Meets codeR DL fnR.entry T fnR.sig := by
    rw [← domain]
    exact ISA.RV64.Typed.Fn.check_sound_leaf fnR codeR T Person.RqFastL4.chkR Person.RqFastL4.calleesR
  let a : Logic.Val × Typed.TokFp :=
    (fun v => if v = 0 then (s.reg 10).toInt else if v = 1 then (s.reg 11).toInt
      else (s.reg 12).toInt, fun _ => [])
  have pre : (fnR.sig.spec T).pre a s := by
    change fnR.sig.Pre T a.1 a.2 s
    rw [sameSignature]
    exact pre_at T s args
  have hentry : Entry DL fnR.entry s := entry
  have typedRun := exec_iff_core_live.mp (hm a s hentry pre)
  have top : Core.Exec ((NoCompiler.ISA.RV64.Rel.Lowered.machU u).step codeR) ((NoCompiler.ISA.RV64.Rel.Lowered.machU u).inD DL)
      (fun _ => True) s :=
    (Core.Exec.mono (fun _ _ => trivial) typedRun).lift (fun _ h => h)
      (fun _ _ h => h.mono (Machine.Perm.le_top _))
      (fun _ _ _ ⟨_, witness⟩ h => witness.restrict h)
  obtain ⟨f, run, _⟩ := Core.Exec.run top
  obtain ⟨n, runN⟩ := run.toN
  obtain ⟨P, hP, _, contract⟩ := rqR_sem
  let ρ : Env := ⟨fun r => Rel.regN s r, fun _ _ => 0, fun _ _ => 0, u⟩
  have checked : (callR.pre (.var 10) (.var 11) (.var 12)).B ρ = true :=
    (preT_iff ρ (.var 10) (.var 11) (.var 12)).mpr args
  obtain ⟨t, _, _, _, steps, pc, live, _⟩ :=
    contract s f n entry.pc entry.live entry.retAligned (hP ρ _ _ _ checked) runN
  exact ⟨t, steps, pc, live⟩

end Person.RqContract
