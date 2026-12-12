import Person.Conv.Contract
import Person.Program.Replacement.HotFalse
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # ConvPerChannel at the function level: the theorem and its contract

**The candidate program** `cRF`: the code a linker produces when `conv_cand.o` replaces
ConvPerChannel — the entry jump at `0x8d3e8` (the call into `nc_conv_patch`), the original's body
at `0x8d3ec` (reached through the fallback `nc_fallback`: the trampoline `addi sp, sp, -352;
j 0x8d3ec` at `0x10e61c`, the original's first instruction then the rest of it), requant at
`0x8dbf4` (the fast one, `Person.RqFastL4.codeR`), and `conv_cand.o` linked at `0x10e000`
(`Person.ConvGuard.codeI`). The original `cLc`: ConvPerChannel and requant from person-orig.

**The contract** (`Pre`, `Obs`):
- LP64 entry: pc at the entry, `ra` outside the function's code and 4-aligned, `sp` 16-aligned
  (`Entry`); the parameter and shape structs above the 112 bytes below `sp` (`Hyp`);
- when the guard holds, the fast path's contract (`FastPre`): the original's typed precondition
  (the buffers the shapes describe: inputs, filter, bias, multipliers and shifts readable, the
  output writable), those buffers outside the 2384 bytes below `sp`, shifts in `[-31, 31]`;
- the result (`Obs`): the candidate's run ends as the original's does: same pc (the return
  address), `x0`/`ra`/`sp`/`gp`/`tp`/`s0..s11`, and every memory byte outside the stack zone
  `[sp - 2400, sp)` — the output buffer included. The candidate may use the 2400 bytes below the
  entry `sp` and nothing else that the original does not write.

The theorems are in `Person.Conv.Function` (`conv_fn` for this program, `conv_fn_obj` for the `.o`
linked against the original requant): with the guard true the fast path (`fast_same`), with it
false the patch and guard leave every register but `t0..t6` and memory outside the 104 bytes
below `sp` as the original's first instruction does (`Person.ConvGuard.guard_false_img`), and the
original's body goes on (`Person.ConvFn.fallback_fast` / `fallback_orig`). -/

set_option maxRecDepth 100000

namespace Person.ConvFn
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64
open NoCompiler.Machine NoCompiler.Rel.Replacement
open Person.ConvHot (Drc ec Dc Dq)
open Person.Conv.FinalImage (cLc cRcF)
open Person.ConvGuard (codeI DI eI codeA DA eA certAlI guard_false_img stepA codeA_run Hyp Guard)
open Person.Conv.Code (instrEqDomB instrEqDom_sound)

/-- The candidate program's code over `Drc` (see the module comment). -/
def cRF : Code :=
  ⟨0x8d3e8#64, #[Person.Conv.Code.jumpW] ++ cLc.words.extract 1 515 ++
    Person.RqFastL4.codeR.words ++ Array.replicate 131296 0#32 ++ codeI.words⟩

/-- The original's body, which `cRcF` leaves as holes. -/
def bodyD : Dom := [(0x8d3ec, 0x8db84 - 0x8d3ec)]

def c0 : Code := ⟨0, #[]⟩

theorem c0_none (p : Word) : c0.instr p = none := by
  simp [Code.instr, Code.fetch, c0]

theorem drc_split (p : Word) (h : Drc.mem p) : (Dc ++ Dq).mem p ∨ bodyD.mem p := by
  unfold Machine.Dom.mem at h ⊢
  simp only [Person.ConvHot.Drc, bodyD, List.any_append, Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr h)

theorem dcq_drc (p : Word) (h : (Dc ++ Dq).mem p) : Drc.mem p := by
  unfold Machine.Dom.mem at h ⊢
  simp only [Person.ConvHot.Drc, List.any_append, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl (.inl h)
  · exact .inr h

theorem eq_dcq : instrEqDomB cRcF cRF (Dc ++ Dq) = true := by native_decide
theorem holes : instrEqDomB cRcF c0 bodyD = true := by native_decide
theorem eq_body : instrEqDomB cLc cRF bodyD = true := by native_decide
theorem eq_I : instrEqDomB codeI cRF DI = true := by native_decide
theorem eq_A : instrEqDomB codeA cLc DA = true := by native_decide
theorem noEcallRF : ∀ u, inDom Drc u → cRF.instr u.pc ≠ some .ecall :=
  NoCompiler.ISA.RV64.Rel.Replacement.Context.noEcallDom_sound (by native_decide)

/-- A step of `cRcF` in `Drc` is one of `cRF` (it never runs a hole). -/
theorem step_lift {t t' : State} (hin : inDom Drc t) (st : stepOf cRcF t t') : stepOf cRF t t' := by
  rcases drc_split _ hin.1 with h | h
  · exact Person.Conv.Compose.step_code (instrEqDom_sound eq_dcq t ⟨h, hin.2⟩) st
  · exfalso
    obtain ⟨i, hi, -⟩ := st.instrOk
    have e := instrEqDom_sound holes t ⟨h, hin.2⟩
    rw [c0_none, hi] at e
    cases e

theorem run_lift {s r : State} (h : Core.Run (stepOf cRcF) (inDom Drc) s r) :
    Core.Run (stepOf cRF) (inDom Drc) s r := by
  induction h with
  | done h => exact .done h
  | step hin st _ ih => exact .step hin (step_lift hin st) ih

/-- A finished run of a piece `c1` in `D1` is a sequence of steps of `c2` in `D2 ⊇ D1` when the two
    agree on `D1`. -/
theorem steps_lift {c1 c2 : Code} {D1 D2 : Dom} (hag : instrEqDomB c1 c2 D1 = true)
    (hsub : ∀ p, D1.mem p → D2.mem p) {a b : State} (r : Core.Run (stepOf c1) (inDom D1) a b) :
    Core.Steps (stepOf c2) (inDom D2) a b := by
  induction r with
  | done _ => exact .refl _
  | step hin st _ ih =>
    exact .step ⟨hsub _ hin.1, hin.2⟩ (Person.Conv.Compose.step_code (instrEqDom_sound hag _ hin) st) ih

theorem run_of_steps {c : Code} {D : Dom} {a b e : State} (h : Core.Steps (stepOf c) (inDom D) a b)
    (r : Core.Run (stepOf c) (inDom D) b e) : Core.Run (stepOf c) (inDom D) a e := by
  induction h with
  | refl => exact r
  | step hin st _ ih => exact .step hin st (ih r)

/-! ## The contract and the theorem -/

/-- **The entry contract**: LP64 entry, the call layout, and the fast path's contract when the
    guard holds. -/
def Pre (T : Typed.TokEnv) (s : State) : Prop :=
  Entry Drc ec s ∧ Hyp s ∧ (Guard s → FastPre T s)

theorem ec_mem : (Dc ++ Dq).mem ec := by native_decide

theorem jal_at_ecF : cRF.instr ec = some (.jal 0 0x80c18#21) := by
  have e := instrEqDom_sound eq_dcq (⟨fun _ => 0, ec, fun _ => 0, [], none⟩ : State) ⟨ec_mem, rfl⟩
  exact e ▸ Person.Conv.Candidate.jal_at_ec


end Person.ConvFn
