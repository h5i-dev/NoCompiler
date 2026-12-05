import RelTests.SumTotal
import NoCompiler.Rel.WalkChunks
-- Whole-program `C[B]` vs `C[B′]` (same layout) through the generic walker `Rel.Walk.walk`:
--
--   0x11100 mv s1, a0 ; mv s2, a1 ; jal ra, B ; mv a0, s1 ; mv a1, s2 ; jal ra, B ;
--           li a7, 93 ; ecall            (exit with the second result)
--   0x11120 B = sumL (left) / sumR (right), RelTests/SumTotal.lean
--
-- The unchanged code is one segment with a Bool table (`chunkOk`, kernel `decide`), no
-- instruction-specific proof. The changed function is the black box `call_abi`
-- (`Rel.equiv_of_typed` via `SumTotal.total_equiv` + `Agree.run_transport`): after a call the
-- states agree only on `Eret` = x0, a0 and the callee-saved registers (sumR leaves the end pointer
-- in a1, sumL leaves 0). Syscalls under any common environment `E`.
namespace RelTests.E2EWalk
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk RelTests.SumTotal

def ofList (l : List Nat) : Reg → Bool := fun r => l.contains r.val

/-- Callee-saved registers and x0 (`Spec.preservedRegs` + 0). -/
def saved : List Nat := [0, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
/-- Agreeing at B's entry: arguments a0, a1, the return address, callee-saved. -/
def E : Reg → Bool := ofList (saved ++ [1, 10, 11])
/-- Agreeing after B returns: a0 and callee-saved. -/
def Eret : Reg → Bool := ofList (saved ++ [10])

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p t ih =>
    rcases p with ⟨k, v⟩
    simp only [List.lookup] at h
    by_cases e : a = k
    · subst e; simp at h; subst h; simp
    · have : (a == k) = false := by simpa using e
      rw [this] at h; exact List.mem_cons_of_mem _ (ih h)

/-- The agreement certificate of B′ (`sumR` at 0x11120). -/
def tbl : List (Word × (Reg → Bool)) :=
  [(0x11120, E), (0x11124, ofList (saved ++ [1, 10, 11, 12])),
   (0x11128, ofList (saved ++ [1, 10, 11, 12])), (0x1112c, ofList (saved ++ [1, 10, 11, 12])),
   (0x11130, ofList (saved ++ [1, 10, 11, 12, 13])), (0x11134, ofList (saved ++ [1, 10, 11, 12, 13])),
   (0x11138, ofList (saved ++ [1, 10, 11, 12, 13])), (0x1113c, ofList (saved ++ [1, 10, 11, 12])),
   (0x11140, ofList (saved ++ [1, 10, 11, 12]))]
def VR (q : Word) : Reg → Bool := match tbl.lookup q with | some v => v | none => Eret

theorem certR : certOk codeR VR Eret = true := by decide +kernel

theorem tbl_keys : tbl.all (fun e => codeR.entries.any (·.1 == e.1)) = true := by decide +kernel

theorem outsideR : ∀ q, (∀ w, (q, w) ∉ codeR.entries) → VR q = Eret := by
  intro q hq
  unfold VR
  cases hl : tbl.lookup q with
  | none => rfl
  | some v =>
    exfalso
    obtain ⟨e, he, hk⟩ := List.any_eq_true.1 (List.all_eq_true.1 tbl_keys (q, v) (lookup_mem hl))
    exact hq e.2 (by simp only [beq_iff_eq] at hk; rw [← hk]; exact he)

theorem VR_ret : ∀ q, sub Eret (VR q) = true := by
  intro q
  unfold VR
  cases hl : tbl.lookup q with
  | none => decide
  | some v =>
    have all : tbl.all (fun e => sub Eret e.2) = true := by decide +kernel
    exact List.all_eq_true.1 all _ (lookup_mem hl)

theorem entries_in : codeR.entries.all (fun e => decide (DR.mem e.1)) = true := by decide +kernel



theorem ret_mask (x : Word) (h : aligned x 4) : (x + (0 : BitVec 12).signExtend 64) &&& ~~~1 = x := by
  have h0 : x.getLsbD 0 = false := by
    unfold aligned at h
    simp [BitVec.getLsbD, Nat.testBit]; omega
  have z : x + (0 : BitVec 12).signExtend 64 = x := by
    have : (0 : BitVec 12).signExtend 64 = 0 := by decide
    rw [this]; bv_omega
  ext i hi
  rw [z]
  simp only [BitVec.getElem_and, BitVec.getElem_not]
  by_cases e : i = 0
  · subst e; simp_all [BitVec.getLsbD_eq_getElem]
  · simp [e]

theorem saved_cases : ∀ r : Reg, Eret r = true → r ≠ 10 → r = 0 ∨ r ∈ preservedRegs := by
  decide

/-- One call of B / B′ from entry states agreeing on `E` (O4's step). The left entry state
    satisfies both signatures (the caller's side of the contract). Result: the same exit and
    events; if no exit, the states agree on `Eret`, the left returns to its `ra`, and the left
    memory is unchanged (sum's signature has no writable capability and no stack). -/
theorem call_abi (T : Typed.TokEnv) (a b : Typed.Val × Typed.TokFp) {tL tR mL mR : State}
    (ag : Agree E tL tR) (heL : Entry DL eL tL)
    (hpL : fnL.sig.Pre T a.1 a.2 tL) (hpR : fnR.sig.Pre T b.1 b.2 tL)
    (bL : NoCompiler.Rel.Run codeL DL tL mL) (bR : NoCompiler.Rel.Run codeR DR tR mR) :
    mL.exit = mR.exit ∧ mL.trace = mR.trace ∧
      (mL.exit = none → Agree Eret mL mR ∧ mL.pc = tL.reg Reg.ra ∧ mL.mem = tL.mem ∧
        Preserved tL mL) := by
  -- move the right run to the left entry state
  have pcR : tR.pc = 0x11120#64 := ag.pc ▸ heL.pc
  have raR : ∀ w, ((tR.reg 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1, w) ∉ codeR.entries := by
    intro w hw
    have e1 : tR.reg 1 = tL.reg 1 := (ag.reg 1 (by decide)).symm
    rw [e1, ret_mask _ heL.retAligned] at hw
    apply heL.ret
    have := of_decide_eq_true (List.all_eq_true.1 entries_in _ hw)
    simpa [DR, DL, fnR, fnL, RelTests.SumTotal.Right.fn_sum_endptr,
      RelTests.SumTotal.Left.fn_sum] using this
  have agR : Agree (VR tR.pc) tR tL := by
    rw [pcR]; exact Agree.symm ag
  obtain ⟨mR', bR', agm⟩ := run_transport certR outsideR bR agR raR
  -- the typed contracts and the certificate, from the one left entry state
  have hcs : tL.setPc eR = tL := by
    have : tL.pc = eR := heL.pc
    cases tL; simp_all [State.setPc]
  have heR : Entry DR eR (tL.setPc eR) := hcs ▸ heL
  obtain ⟨-, doneL, doneR, obs⟩ := total_equiv T tL a b heL hpL heR (hcs ▸ hpR)
  have bR'' : NoCompiler.Rel.Run codeR DR (tL.setPc eR) mR' := hcs ▸ bR'
  obtain ⟨hpc, hex, htr, hregs, hmem⟩ := obs mL mR' bL bR''
  have agm' := Agree.symm (agm.mono (sub_sound (VR_ret mR.pc)))
  refine ⟨hex.trans agm'.exit, htr.trans agm'.trace, fun ex => ?_⟩
  obtain ⟨_, hra, presL, _⟩ : mL.exit = none ∧ mL.pc = tL.reg Reg.ra ∧ Preserved tL mL ∧ _ := by
    rcases doneL mL bL with h | ⟨hx, _⟩
    · exact h
    · exact absurd ex hx
  obtain ⟨_, _, presR, _⟩ : mR'.exit = none ∧ _ ∧ Preserved (tL.setPc eR) mR' ∧ _ := by
    rcases doneR mR' bR'' with h | ⟨hx, _⟩
    · exact h
    · exact absurd (hex ▸ ex) hx
  have frame : mL.mem = tL.mem := by
    have hv := (Typed.Fn.check_sound_leaf fnL codeL T chkL rfl).frame a tL heL hpL
    funext x
    refine (Exec.run_all hv mL bL).2 x ?_
    rintro ⟨r, hr, hm⟩
    simp [Spec.perm, Typed.Sig.spec, Typed.Sig.writeRegions, Typed.Sig.entryCaps, fnL,
      RelTests.SumTotal.Left.fn_sum, RelTests.SumTotal.Left.sig_sum, Typed.Cap.exclusive,
      Spec.stackRegion] at hr
    subst hr
    simp [Region.mem] at hm
  have mem0 : ∀ x, mL.mem x = mR'.mem x := fun x => hmem x (by
    rw [show cert.obs.zone = 0 from rfl]; simp [Spec.stackRegion, Region.mem])
  refine ⟨⟨hpc.trans agm'.pc, funext fun x => (mem0 x).trans (congrFun agm'.mem x),
    htr.trans agm'.trace, hex.trans agm'.exit, fun r hr => ?_⟩, hra, frame, presL⟩
  by_cases r10 : r = 10
  · subst r10; exact (hregs 10 (by decide)).trans (agm'.reg 10 (by decide))
  · rcases saved_cases r hr r10 with h0 | hs
    · subst h0; simp [State.reg]
    · -- callee-saved: both sides preserve the common entry value
      have hR := presR r hs
      rw [hcs] at hR
      rw [presL r hs, ← agm'.reg r hr, hR]

/-! ## The program, as segments -/

def ctx2 : Array (BitVec 32) :=
  #[0x00050493#32, 0x00058913#32, 0x018000ef#32, 0x00048513#32,
    0x00090593#32, 0x00c000ef#32, 0x05d00893#32, 0x00000073#32]

def all : Reg → Bool := fun _ => true

/-- Registers known equal at each pc of the unchanged code. -/
def Vtbl : List (Word × (Reg → Bool)) :=
  [(0x11100, all), (0x11104, all), (0x11108, all), (0x1110c, Eret),
   (0x11110, ofList (saved ++ [10])), (0x11114, ofList (saved ++ [10, 11])),
   (0x11118, Eret), (0x1111c, ofList (saved ++ [10, 17]))]
def V (q : Word) : Reg → Bool := match Vtbl.lookup q with | some v => v | none => Eret

/-- Left constants (only `a7 = 93` before the ECALL). -/
def K (q : Word) : Konst := if q = 0x1111c#64 then [(17, 93#64)] else []

def segC : Seg := { base := 0x11100#64, n := 8, words := ctx2 }
def segL : Seg := { base := 0x11120#64, n := 9, words := codeL.words, ctx := false }
def segR : Seg := { base := 0x11120#64, n := 9, words := codeR.words, ctx := false }
def segsL : List Seg := [segC, segL]
def segsR : List Seg := [segC, segR]
def PA : Code := image 0x11100#64 segsL
def PB : Code := image 0x11100#64 segsR

def T : Tab :=
  { D := DL, e := eL, V := V, K := K, Ein := E, Eret := Eret, cov := covOf segsL,
    Vind := all, Kind := [(17, 93#64)] }

theorem layL : laid 0x11100#64 (2 ^ 64 - 1) segsL = true := by decide
theorem layR : laid 0x11100#64 (2 ^ 64 - 1) segsR = true := by decide
theorem szL : AllP (fun s => s.words.size = s.n) segsL := by dsimp only [segsL, segsR, AllP]; exact ⟨by decide, by decide, trivial⟩
theorem szR : AllP (fun s => s.words.size = s.n) segsR := by dsimp only [segsL, segsR, AllP]; exact ⟨by decide, by decide, trivial⟩
theorem dL : DL = [(segL.base, 4 * segL.n)] := by decide
theorem dom_eq : DR = DL := by decide

theorem rows : RowsOk PA PB T :=
  rowsOk_of_segs (findOk_list _) rfl layL layR szL szR
    (same_of_AllP2 (by dsimp only [segsL, segsR, AllP2]; exact ⟨fun _ => rfl, fun h => absurd h (by decide), trivial⟩))
    (by dsimp only [segsL, AllP]; exact ⟨fun _ => by decide +kernel, fun h => absurd h (by decide), trivial⟩)

theorem covD : ∀ q, T.cov q = true → ¬ T.D.mem q :=
  covD_of_points (a := 0x11120#64) (len := 36) (by decide) (by decide +kernel)

theorem agreeL : ∀ pc, DL.mem pc → PA.instr pc = codeL.instr pc := by
  rw [dL]; exact instr_of_seg (k := 1) layL szL rfl

theorem agreeR : ∀ pc, DL.mem pc → PB.instr pc = codeR.instr pc := by
  rw [dL]; exact instr_of_seg (k := 1) (s := segR) layR szR rfl

theorem indirect {Env : Walk.Env} {s : State} :
    ∀ u u' rd rs off, Reach Env PA s u → T.cov u.pc = true →
      PA.instr u.pc = some (.jalr rd rs off) → StepE Env PA Perm.top u u' → T.cov u'.pc = true :=
  indirect_of_noJalr rows
  (noJalr_of_segs (findOk_list _) rfl layL szL (by dsimp only [segsL, AllP]; exact ⟨fun _ => by decide +kernel, fun h => absurd h (by decide), trivial⟩))

theorem no_ecall_R : ∀ pc, DL.mem pc → PB.instr pc ≠ some .ecall := by
  rw [dL]; exact noEcall_of_seg (k := 1) (s := segR) layR szR rfl (by decide +kernel)

/-- Whole-program partial equivalence, in every common environment `E`. Hypothesis `callPre`
    (O3, the caller's side of the contract): every reachable call of B satisfies the callee
    signatures and has an aligned sp. It is what a typed proof of the caller provides at its call
    sites; nothing else about the unchanged code is proved by hand. -/
theorem e2e (Env : Walk.Env) (TE : Typed.TokEnv) (s l r : State) (hpc : s.pc = 0x11100#64)
    (callPre : ∀ u, Reach Env PA s u → u.pc = eL →
      aligned (u.reg Reg.sp) 16 ∧ ∃ a b : Typed.Val × Typed.TokFp,
        fnL.sig.Pre TE a.1 a.2 u ∧ fnR.sig.Pre TE b.1 b.2 u)
    (runL : Core.Run (StepE Env PA Perm.top) Live s l)
    (runR : Core.Run (StepE Env PB Perm.top) Live s r) :
    l.exit = r.exit ∧ l.trace = r.trace := by
  refine walk (T := T) rows covD agreeL agreeR indirect ?_
    (by rw [hpc]; decide) (by rw [hpc]; intro x hx; simp [T, K] at hx) runL runR
  intro uE t m mR rE pE xE agE raD raA bL bR
  obtain ⟨sp, a, b, hpL, hpR⟩ := callPre uE rE pE
  obtain ⟨ex, tr, ret⟩ := call_abi TE a b agE ⟨pE, xE, raD, raA, sp⟩ hpL hpR bL (dom_eq ▸ (show NoCompiler.Rel.Run codeR DL t mR from bR))
  exact ⟨ex, tr, fun hx => let ⟨ag, pc, _, pres⟩ := ret hx; ⟨ag, pc, pres⟩⟩

/-- Totality of B′ from an agreeing entry state: the typed proof of B′ (`total_equiv`'s first
    conjunct) gives a finished run from the left entry state; `run_transport` moves it. -/
theorem call_total (TE : Typed.TokEnv) (a b : Typed.Val × Typed.TokFp) {tL tR : State}
    (ag : Agree E tL tR) (heL : Entry DL eL tL)
    (hpL : fnL.sig.Pre TE a.1 a.2 tL) (hpR : fnR.sig.Pre TE b.1 b.2 tL) :
    ∃ mR, NoCompiler.Rel.Run codeR DR tR mR := by
  have hcs : tL.setPc eR = tL := by
    have : tL.pc = eR := heL.pc
    cases tL; simp_all [State.setPc]
  obtain ⟨⟨-, sR, -, bR⟩, -⟩ := total_equiv TE tL a b heL hpL (hcs ▸ heL) (hcs ▸ hpR)
  rw [hcs] at bR
  have raL : ∀ w, ((tL.reg 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1, w) ∉ codeR.entries := by
    intro w hw
    rw [ret_mask _ heL.retAligned] at hw
    apply heL.ret
    have := of_decide_eq_true (List.all_eq_true.1 entries_in _ hw)
    simpa [DR, DL, fnR, fnL, RelTests.SumTotal.Right.fn_sum_endptr,
      RelTests.SumTotal.Left.fn_sum] using this
  have agL : Agree (VR tL.pc) tL tR := by
    rw [show tL.pc = 0x11120#64 from heL.pc]; exact ag
  obtain ⟨mR, bR', -⟩ := run_transport certR outsideR bR agL raL
  exact ⟨mR, bR'⟩

/-- **Left finishes ⇒ right finishes alike** (in every common environment): `C[B′]` is never
    stuck or diverging where `C[B]` finishes. B and B′ themselves finish and access only what
    their signatures allow (typed checker); the unchanged code steps in lockstep. -/
theorem e2e_total (Env : Walk.Env) (TE : Typed.TokEnv) (s l : State) (hpc : s.pc = 0x11100#64)
    (callPre : ∀ u, Reach Env PA s u → u.pc = eL →
      aligned (u.reg Reg.sp) 16 ∧ ∃ a b : Typed.Val × Typed.TokFp,
        fnL.sig.Pre TE a.1 a.2 u ∧ fnR.sig.Pre TE b.1 b.2 u)
    (runL : Core.Run (StepE Env PA Perm.top) Live s l) :
    ∃ r, Core.Run (StepE Env PB Perm.top) Live s r ∧ l.exit = r.exit ∧ l.trace = r.trace := by
  refine walk_total (T := T) rows covD agreeL agreeR no_ecall_R indirect ?_ ?_
    (by rw [hpc]; decide) (by rw [hpc]; intro x hx; simp [T, K] at hx) runL
  · intro uE t m mR rE pE xE agE raD raA bL bR
    obtain ⟨sp, a, b, hpL, hpR⟩ := callPre uE rE pE
    obtain ⟨ex, tr, ret⟩ := call_abi TE a b agE ⟨pE, xE, raD, raA, sp⟩ hpL hpR bL (dom_eq ▸ (show NoCompiler.Rel.Run codeR DL t mR from bR))
    exact ⟨ex, tr, fun hx => let ⟨ag, pc, _, pres⟩ := ret hx; ⟨ag, pc, pres⟩⟩
  · intro uE t m rE pE xE agE raD raA _
    obtain ⟨sp, a, b, hpL, hpR⟩ := callPre uE rE pE
    obtain ⟨mR, bR⟩ := call_total TE a b agE ⟨pE, xE, raD, raA, sp⟩ hpL hpR
    exact ⟨mR, show NoCompiler.Rel.Run codeR DL t mR from dom_eq ▸ bR⟩

end RelTests.E2EWalk
-- Axiom audit (expected: propext, Classical.choice, Quot.sound).
#print axioms RelTests.E2EWalk.e2e
#print axioms RelTests.E2EWalk.e2e_total
