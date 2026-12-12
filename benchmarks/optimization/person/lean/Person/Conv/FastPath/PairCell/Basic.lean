import Person.Conv.FastPath.Body
import Person.Conv.FastPath.CandidateBody
import Person.Conv.Arithmetic.Finish
open NoCompiler.ISA.RV64

/-! Local comparison for one pair at the final image's machine-code addresses. -/

namespace Person.Conv.FastPath.PairCell.Basic
open Person.Fast

set_option maxRecDepth 10000

open NoCompiler NoCompiler.Machine NoCompiler.Rel Person.Conv.FastPath.Compare
open Person.Conv.FinalImage (cLc cRcF)
open Person.ConvHot (Drc)

private abbrev body := Person.Conv.FastPath.Body.instrs 0xfff7f#20 0x77c#12 0xfff7f#20 0x708#12

private theorem code : Person.Conv.Run.HasI cRcF 0x10e2e0#64
    (body ++ Person.Conv.FastPath.PairDot.instrs) :=
  Person.Conv.FastPath.CandidateBody.hasI_of_check (by native_decide)

private theorem bodyDom : Dom.sub ([(0x10e2e0, 4 * body.length)] : Dom) Drc :=
  Dom.sub_of_subB (by native_decide)

private theorem dotDom : Dom.sub
    ([(0x10e558, 4 * Person.Conv.FastPath.PairDot.instrs.length)] : Dom) Drc :=
  Dom.sub_of_subB (by native_decide)

/-- At the candidate's actual pair-dot return, both lanes are the corresponding
scalar sums. The packed buffer refers to filter memory before the packing writes. -/
theorem reach_lanes {P : Perm} {s : State} {B input flt : Word}
    {filterMem : Word → NoCompiler.Byte} {n j : Nat}
    (hn : 0 < n) (hdepth : n ≤ 32) (alignedB : aligned B 8)
    (rdx : ∀ i, i < 8 * n → P.canRead (input + BitVec.ofNat 64 i) 1)
    (frame : P.canRead B 2384)
    (pc : s.pc = 0x10e4a4#64) (live : s.exit = none)
    (sp : s.reg 2 = B) (pixel : s.reg 21 = input)
    (depth : loadVal .ld s.mem (B + 112#64) = BitVec.ofNat 64 n)
    (buf : ∀ i < 8 * n, loadVal .ld s.mem (B + BitVec.ofNat 64 (136 + 8 * i)) =
      Person.Conv.FastPath.Body.packed filterMem flt (8 * n) j i) :
    Reach cRcF P Drc (fun t =>
      t.pc = 0x10e4b8#64 ∧ t.exit = none ∧ t.mem = s.mem ∧
      lane (t.reg 10) 0 =
        accL (8 * n) (fun i => sb filterMem (flt + BitVec.ofNat 64 (2 * j * (8 * n) + i)))
          (fun i => sb s.mem (input + BitVec.ofNat 64 i) + 128) ∧
      lane (t.reg 10) 1 =
        accL (8 * n) (fun i => sb filterMem (flt + BitVec.ofNat 64 (2 * j * (8 * n) + i + 8 * n)))
          (fun i => sb s.mem (input + BitVec.ofNat 64 i) + 128)) s := by
  have run := Person.Conv.FastPath.Body.cell_dot code bodyDom dotDom hn hdepth (by decide)
    alignedB rdx frame pc live sp pixel depth buf
  apply NoCompiler.ISA.RV64.Reach.mono _ run
  intro t ht
  rcases ht with ⟨npc, hlive, hmem, ha, _⟩
  refine ⟨npc, hlive, hmem, ?_⟩
  rw [ha]
  exact cmp_lanes n (by omega) _ _ _
    (fun i _ => sb_range _ _)
    (fun i _ => by
      have hb := sb_range s.mem (input + BitVec.ofNat 64 i)
      unfold sb at hb
      omega)

private theorem stored_byte {c : Code} {P : Perm} {s t : State} {base : Reg}
    {off : BitVec 12} (instr : c.instr s.pc = some (.store .sb base 10 off))
    (step : Step c P s t) :
    t.mem (ea s base off) = (s.reg 10).setWidth 8 := by
  cases step with
  | exec _ fetch _ effect =>
    rw [instr] at fetch
    cases fetch
    have ha : aligned (ea s base off) StOp.sb.width := by
      change (ea s base off).toNat % 1 = 0
      exact Nat.mod_one _
    simp only [exec, ite_eq_left ha, Option.some.injEq] at effect
    cases effect
    simp only [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setMem, StOp.width, writeLE]
    rfl
  | sys _ fetch _ => simp [instr] at fetch

/-- The original loop has multiple store sites. These are the byte stores
from a0 through a1 in the final proof's original code. -/
def scalarStores : List Word :=
  [0x8d680, 0x8d848, 0x8d90c, 0x8d9fc, 0x8daa0, 0x8db50, 0x8dbec]

private theorem scalar_instr {pc : Word} (h : pc ∈ scalarStores) :
    cLc.instr pc = some (.store .sb 11 10 0) :=
  List.all_eq_true.mp (by native_decide :
    scalarStores.all (fun p => cLc.instr p == some (.store .sb 11 10 0)) = true) pc h
    |> beq_iff_eq.mp

/-- Offset used by the even or odd channel's store in the candidate. -/
def pairOffset (e : Fin 2) : BitVec 12 := if e = 0 then -1 else 0

def pairStore (e : Fin 2) : Word := if e = 0 then 0x10e500 else 0x10e48c

private theorem pair_instr (e : Fin 2) :
    cRcF.instr (pairStore e) = some (.store .sb 23 10 (pairOffset e)) := by
  by_cases h : e = 0
  · subst e
    native_decide
  · have h1 : e = 1 := by
      apply Fin.ext
      have h0 : e.val ≠ 0 := fun he => h (Fin.ext he)
      have := e.isLt
      change e.val = 1
      omega
    subst e
    native_decide

private def finishCode (e : Fin 2) : List Instr :=
  [.rwop .addw 10 10 25, .rop .max 10 10 27, .rop .min 10 10 9,
   .store .sb 23 10 (pairOffset e)]

private theorem finish_bound (e : Fin 2) :
    Person.Conv.Run.HasI cRcF (pairStore e - 12) (finishCode e) ∧
    Dom.sub ([(pairStore e - 12, 16)] : Dom) Drc := by
  refine ⟨Person.Conv.FastPath.CandidateBody.hasI_of_check ?_, Dom.sub_of_subB ?_⟩
  all_goals
    rcases e with ⟨e, he⟩
    have h : e = 0 ∨ e = 1 := by omega
    rcases h with rfl | rfl
    · rw [show (⟨0, he⟩ : Fin 2) = 0 by rfl]
      native_decide
    · rw [show (⟨1, he⟩ : Fin 2) = 1 by rfl]
      native_decide

/-- The four candidate instructions after requant returns write the low byte
of the offset-and-clamped result at the selected lane's address. -/
theorem reach_candidate_store {P : Perm} {s : State} (e : Fin 2)
    (pc : s.pc = pairStore e - 12) (live : s.exit = none)
    (writable : P.canWrite (ea s 23 (pairOffset e)) 1) :
    Reach cRcF P Drc (fun t => t.mem (ea s 23 (pairOffset e)) =
      (evalR .min (evalR .max (evalRW .addw (s.reg 10) (s.reg 25)) (s.reg 27))
        (s.reg 9)).setWidth 8) s := by
  obtain ⟨code, dom⟩ := finish_bound e
  have dom' : Dom.sub ([(pairStore e - 12, 4 * (finishCode e).length)] : Dom) Drc := dom
  have ep : s.pc = pairStore e - 12 + BitVec.ofNat 64 (4 * 0) := by simpa using pc
  apply Person.Conv.Run.stepAt code dom' (by change 16 < 2 ^ 64; decide) 0 (by change 0 < 4; decide) ep live trivial
  simp only [finishCode, List.getElem_cons_zero, exec, NoCompiler.ISA.RV64.Reach.opt_some]
  apply Person.Conv.Run.stepAt code dom' (by change 16 < 2 ^ 64; decide) 1 (by change 1 < 4; decide)
  · simp only [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, pc]
    rfl
  · exact live
  · trivial
  simp only [finishCode, List.getElem_cons_succ, List.getElem_cons_zero, exec, NoCompiler.ISA.RV64.Reach.opt_some]
  apply Person.Conv.Run.stepAt code dom' (by change 16 < 2 ^ 64; decide) 2 (by change 2 < 4; decide)
  · simp only [NoCompiler.ISA.RV64.State.setPc, pc]
    bv_omega
  · exact live
  · trivial
  simp only [finishCode, List.getElem_cons_succ, List.getElem_cons_zero, exec, NoCompiler.ISA.RV64.Reach.opt_some]
  apply Person.Conv.Run.stepAt code dom' (by change 16 < 2 ^ 64; decide) 3 (by change 3 < 4; decide)
  · simp only [NoCompiler.ISA.RV64.State.setPc, pc]
    bv_omega
  · exact live
  · simpa [finishCode, InstrOk, StOp.width, ea, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.reg, NoCompiler.ISA.RV64.State.upd] using writable
  have alignedStore (a : Word) : aligned a StOp.sb.width := Person.Conv.Run.aligned_one a
  simp only [finishCode, List.getElem_cons_succ, List.getElem_cons_zero, exec,
    ite_eq_left (alignedStore _), NoCompiler.ISA.RV64.Reach.opt_some]
  apply Core.Reach.done
  simp only [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setMem, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.reg, ea, NoCompiler.ISA.RV64.State.upd, StOp.width, writeLE,
    Fin.reduceEq, ite_false, ite_true]
  rfl

private theorem split_at_reach {c : Code} {D : Dom} {Q : State → Prop}
    {s sf : State} {n : Nat}
    (run : Core.Run.N (Step c Perm.top) (NoCompiler.ISA.RV64.Rel.inDom D) n s sf)
    (reach : Reach c Perm.top D Q s) :
    ∃ t k, Core.Steps (Step c Perm.top) (NoCompiler.ISA.RV64.Rel.inDom D) s t ∧
      Core.Run.N (Step c Perm.top) (NoCompiler.ISA.RV64.Rel.inDom D) k t sf ∧ k ≤ n ∧ Q t := by
  induction run with
  | done outside =>
    cases reach with
    | done h => exact ⟨_, 0, .refl _, .done outside, Nat.le_refl _, h⟩
    | step inside next _ =>
      obtain ⟨_, step⟩ := next
      obtain ⟨_, _, _, live⟩ := step.instrOk
      exact (outside ⟨inside, live⟩).elim
  | step inside step rest ih =>
    cases reach with
    | done h => exact ⟨_, _, .refl _, .step inside step rest, Nat.le_refl _, h⟩
    | step _ _ cont =>
      obtain ⟨t, k, steps, tail, le, h⟩ := ih (cont _ step)
      exact ⟨t, k, .step inside step steps, tail, Nat.le.step le, h⟩

/-- A candidate run entering requant at either call splits at its return.
The return's verified store suffix writes the byte computed by the shared
requant function, offset and clamp. The writable address is unchanged by the call. -/
theorem candidate_call_store {s sf : State} {n : Nat} (e : Fin 2)
    (pc : s.pc = 0x8dbf4#64) (live : s.exit = none)
    (ret : s.reg 1 = pairStore e - 12)
    (args : Person.RqContract.PreW (s.reg 10) (s.reg 11) (s.reg 12))
    (run : Core.Run.N (Step cRcF Perm.top) (NoCompiler.ISA.RV64.Rel.inDom Drc) n s sf) :
    ∃ t k, Core.Steps (Step cRcF Perm.top) (NoCompiler.ISA.RV64.Rel.inDom Drc) s t ∧
      Core.Run.N (Step cRcF Perm.top) (NoCompiler.ISA.RV64.Rel.inDom Drc) k t sf ∧ k < n ∧
      t.mem (ea s 23 (pairOffset e)) =
        (evalR .min
          (evalR .max (evalRW .addw (uq 0 (s.reg 10) (s.reg 11) (s.reg 12)) (s.reg 25))
            (s.reg 27)) (s.reg 9)).setWidth 8 := by
  obtain ⟨Pre, pre, retOk, call⟩ := Person.Conv.FinalImage.callR
  let ρ : Env := ⟨Rel.regN s, fun _ _ => 0, fun _ => s.mem, uq⟩
  have checked : (Person.RqContract.callR.pre (.var 10) (.var 11) (.var 12)).B ρ = true :=
    (Person.RqContract.preT_iff ρ (.var 10) (.var 11) (.var 12)).mpr args
  have alignedRet : Person.RqContract.callR.retB (s.reg 1) = true := by
    rw [ret]
    rcases e with ⟨e, he⟩
    have h : e = 0 ∨ e = 1 := by omega
    rcases h with rfl | rfl
    · change Person.RqContract.callR.retB (pairStore 0 - 12) = true
      decide
    · change Person.RqContract.callR.retB (pairStore 1 - 12) = true
      decide
  obtain ⟨u, m, rest, lt, steps, upc, ulive, regs, _⟩ :=
    call s sf n pc live (retOk _ alignedRet) (pre ρ _ _ _ checked) run
  have h10 := regs 10 (by decide)
  have h9 := regs 9 (by decide)
  have h23 := regs 23 (by decide)
  have h25 := regs 25 (by decide)
  have h27 := regs 27 (by decide)
  change u.reg 10 = uq 0 (s.reg 10) (s.reg 11) (s.reg 12) at h10
  change u.reg 9 = s.reg 9 at h9
  change u.reg 23 = s.reg 23 at h23
  change u.reg 25 = s.reg 25 at h25
  change u.reg 27 = s.reg 27 at h27
  have suffix := reach_candidate_store (s := u) e (upc.trans ret) ulive (Machine.Perm.top_canWrite _ _)
  obtain ⟨t, k, finish, tail, le, byte⟩ := split_at_reach rest suffix
  exact ⟨t, k, steps.trans finish, tail, Nat.lt_of_le_of_lt le lt, by
    simpa only [ea, h10, h9, h23, h25, h27] using byte⟩

/-- Compare actual store steps for one matched cell. The local execution
obligations end at the stores: their addresses match and the finish template is
evaluated with the indicated accumulator and the same channel operands. -/
theorem same_store {PL PR : Perm} {l r l' r' : State} {w0 : Nat → Word}
    {m : Word → NoCompiler.Byte} {oc : Nat} {e : Fin 2} {acc : BitVec 32} {packed : Word}
    {ρL ρR : Env}
    (siteL : l.pc ∈ scalarStores) (siteR : r.pc = pairStore e)
    (stepL : Step cLc PL l l') (stepR : Step cRcF PR r r')
    (addr : ea l 11 0 = ea r 23 (pairOffset e))
    (accEq : lane packed e.val = acc)
    (valueL : l.reg 10 = finTU.W ρL) (valueR : r.reg 10 = finTU.W ρR)
    (uL : ρL.u = uq) (uR : ρR.u = uq)
    (argsL : ∀ i ∈ [10, 13, 15, 17, 200, 201, 202, 203],
      ρL.w i = (finEnvU w0 m oc acc).w i)
    (argsR : ∀ i ∈ [10, 13, 15, 17, 200, 201, 202, 203],
      ρR.w i = (finEnvU w0 m oc (lane packed e.val)).w i) :
    l'.mem (ea l 11 0) = r'.mem (ea l 11 0) := by
  have instrR : cRcF.instr r.pc = some (.store .sb 23 10 (pairOffset e)) :=
    siteR.symm ▸ pair_instr e
  have hL := stored_byte (scalar_instr siteL) stepL
  have hR := stored_byte instrR stepR
  rw [← addr] at hR
  rw [hL, hR, valueL, valueR, finTU_W uL argsL, finTU_W uR argsR, accEq]

private theorem low_mask (v : Word) :
    (evalR .and v 0xff#64).setWidth 8 = v.setWidth 8 := by
  simp only [evalR]
  bv_decide

private theorem finish_byte (ρ : Env) :
    (finTU.W ρ).setWidth 8 =
      (evalR .min (evalR .max
        (evalRW .addw
          (ρ.u 0 (if ρ.w 17 = 0 then ρ.w 200 else evalRW .addw (ρ.w 203) (ρ.w 200))
            (ρ.w 201) (ρ.w 202)) (ρ.w 13)) (ρ.w 15)) (ρ.w 10)).setWidth 8 := by
  have min_comm (a b : Word) : evalR .min a b = evalR .min b a := by
    simp only [evalR]
    bv_decide
  by_cases bias : ρ.w 17 = 0#64 <;>
    simp [finTU, Tm.W, Tm.eval, V.W, V.B, evalBr, bias, low_mask, min_comm]

/-- Match the original's actual store against the candidate run from requant
entry through its store. Only the original's finish and the candidate's
call-site operand correspondence are needed at this boundary. -/
theorem scalar_store_matches_candidate_call
    {P : Perm} {l l' s sf : State} {n : Nat} (e : Fin 2) (ρ : Env)
    (siteL : l.pc ∈ scalarStores) (stepL : Step cLc P l l')
    (pc : s.pc = 0x8dbf4#64) (live : s.exit = none)
    (ret : s.reg 1 = pairStore e - 12)
    (args : Person.RqContract.PreW (s.reg 10) (s.reg 11) (s.reg 12))
    (run : Core.Run.N (Step cRcF Perm.top) (NoCompiler.ISA.RV64.Rel.inDom Drc) n s sf)
    (addr : ea l 11 0 = ea s 23 (pairOffset e))
    (valueL : l.reg 10 = finTU.W ρ) (contract : ρ.u = uq)
    (a0 : s.reg 10 = if ρ.w 17 = 0 then ρ.w 200 else evalRW .addw (ρ.w 203) (ρ.w 200))
    (a1 : s.reg 11 = ρ.w 201) (a2 : s.reg 12 = ρ.w 202)
    (offset : s.reg 25 = ρ.w 13) (lo : s.reg 27 = ρ.w 15) (hi : s.reg 9 = ρ.w 10) :
    ∃ t k, Core.Steps (Step cRcF Perm.top) (NoCompiler.ISA.RV64.Rel.inDom Drc) s t ∧
      Core.Run.N (Step cRcF Perm.top) (NoCompiler.ISA.RV64.Rel.inDom Drc) k t sf ∧ k < n ∧
      l'.mem (ea l 11 0) = t.mem (ea l 11 0) := by
  obtain ⟨t, k, steps, tail, lt, byte⟩ := candidate_call_store e pc live ret args run
  refine ⟨t, k, steps, tail, lt, ?_⟩
  rw [stored_byte (scalar_instr siteL) stepL, addr, byte, valueL, finish_byte, contract,
    a0, a1, a2, offset, lo, hi]

end Person.Conv.FastPath.PairCell.Basic
