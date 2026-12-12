import Person.Requant.ContractCandidate
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# The two requants compute the same a0 (from the existing region equivalence)

`rq_eq`: where `PreW` holds, the candidate's a0 function equals the original's. Proof: an entry
state built from the three arguments satisfies `region_equiv`'s entry condition; the original's
finished run from it ends with a0 = `uL 0` (its contract, `rqL_sem`), the matched candidate run
with a0 = `uR 110` (`rqR0_sem`), and the region equivalence says the two a0 agree.
-/
namespace Person.RqContract
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.ISA.RV64.Rel.Replacement.Context
  NoCompiler.Deployment.RV64

/-- requant's precondition on its arguments (the signature's `where`). -/
def PreW (a b x : Word) : Prop :=
  -2^31 ≤ a.toInt ∧ a.toInt < 2^31 ∧ -2^31 ≤ b.toInt ∧ b.toInt < 2^31 ∧
    -31 ≤ x.toInt ∧ x.toInt ≤ 31

/-- An entry state of requant with the arguments `a`, `b`, `x` (ra = sp = 0, memory zero). -/
def st0 (a b x : Word) : State :=
  ⟨fun r => if r.val = 10 then a else if r.val = 11 then b else if r.val = 12 then x else 0,
    0x8dbf4, fun _ => 0, [], none⟩

theorem st0_reg (a b x : Word) (r : NoCompiler.Reg) :
    (st0 a b x).reg r = if r.val = 10 then a else if r.val = 11 then b else if r.val = 12 then x else 0 := by
  unfold NoCompiler.ISA.RV64.State.reg st0
  split
  · rename_i h; subst h; rfl
  · rfl

theorem toInt_mod (a : Word) : ((a.toNat : Int)) % 18446744073709551616 = a.toInt % 18446744073709551616 := by
  rw [BitVec.toInt_eq_toNat_bmod]; unfold Int.bmod; simp only []; split <;> omega

theorem pre_at (T : Typed.TokEnv) (s : State) (h : PreW (s.reg 10) (s.reg 11) (s.reg 12)) :
    Person.RqFastL4.fnL.sig.Pre T
      (fun v => if v = 0 then (s.reg 10).toInt else if v = 1 then (s.reg 11).toInt
        else (s.reg 12).toInt) (fun _ => []) s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Person.RqFastL4.fnL, Person.RqFastL4.left.fn_rq, Person.RqFastL4.left.sig_rq,
      List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp (config := {decide := true}) [Typed.HasInt, Logic.IExpr.eval, toInt_mod]
  · show Logic.Constr.eval _ _ = true
    simp [Person.RqFastL4.fnL, Person.RqFastL4.left.fn_rq, Person.RqFastL4.left.sig_rq,
      Logic.Constr.eval, Logic.IExpr.eval]
    omega
  · intro c hc
    simp [Person.RqFastL4.fnL, Person.RqFastL4.left.fn_rq, Person.RqFastL4.left.sig_rq,
      Typed.Sig.entryCaps] at hc
  · intro i j hi
    simp [Person.RqFastL4.fnL, Person.RqFastL4.left.fn_rq, Person.RqFastL4.left.sig_rq,
      Typed.Sig.entryCaps] at hi
  · intro c hc
    simp [Person.RqFastL4.fnL, Person.RqFastL4.left.fn_rq, Person.RqFastL4.left.sig_rq,
      Typed.Sig.entryCaps] at hc
  · simp [Person.RqFastL4.fnL, Person.RqFastL4.left.fn_rq, Person.RqFastL4.left.sig_rq]

theorem pre_st0 (T : Typed.TokEnv) {a b x : Word} (h : PreW a b x) :
    Person.RqFastL4.fnL.sig.Pre T
      (fun v => if v = 0 then a.toInt else if v = 1 then b.toInt else x.toInt) (fun _ => [])
      (st0 a b x) := by
  simpa (config := {decide := true}) only [st0_reg, ite_true, ite_false] using
    pre_at T (st0 a b x) (by simpa (config := {decide := true}) only [st0_reg, ite_true, ite_false] using h)

theorem st0_args (a b x : Word) : Rel.regN (st0 a b x) 10 = a ∧ Rel.regN (st0 a b x) 11 = b ∧
    Rel.regN (st0 a b x) 12 = x ∧ Rel.regN (st0 a b x) 1 = 0 := by
  simp (config := {decide := true}) [Rel.regN, st0_reg]

theorem regionD : regionDL Person.RqFastL4.fnL [] = DL := by decide +kernel

/-- The end of a run reached at a pc outside `DL` is the run's last state. -/
theorem runN_out {u0 : Nat → Word → Word → Word → Word} {c : Code} {m : Nat} {s f : State}
    (h : RunN (M := NoCompiler.ISA.RV64.Rel.Lowered.machU u0) c DL m s f) (hpc : ¬ Machine.Dom.mem DL s.pc) : f = s := by
  cases h with
  | done _ => rfl
  | step hd _ _ => exact absurd hd.1 hpc

/-- **The candidate's a0 is the original's where the precondition holds**, from the region
    equivalence. -/
theorem rq_eq (T : Typed.TokEnv) {a b x : Word} (h : PreW a b x) : uR 110 a b x = uL 0 a b x := by
  have hra : (st0 a b x).reg 1 = 0 := by simp (config := {decide := true}) [st0_reg]
  have hE : NoCompiler.ISA.RV64.Entry (regionDL Person.RqFastL4.fnL []) Person.RqFastL4.fnL.entry (st0 a b x) :=
    ⟨rfl, rfl, by rw [hra, regionD]; decide, by rw [hra]; decide,
      by rw [show (st0 a b x).reg Reg.sp = 0 by simp (config := {decide := true}) [st0_reg, Reg.sp]]; decide⟩
  have hP : sigPreRdV Person.RqFastL4.fnL Person.RqFastL4.fnR T (fun _ => False) (st0 a b x) :=
    ⟨(_, _), pre_st0 T h, fun _ _ h => h⟩
  have hAg : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ (fun _ => False) (st0 a b x) (st0 a b x) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  obtain ⟨hex, hrun⟩ := Person.RqFastL4.region_equiv T (fun _ => False) _ _ hE hP hAg
  obtain ⟨l', hl', -⟩ := Core.Exec.run hex
  obtain ⟨r', hr', hag⟩ := hrun l' hl'
  have hu6 : ∀ k, k < 6 → u k = uL k := fun k hk => by funext a b x; simp [u, hk]
  obtain ⟨ha, hb, hx, h1⟩ := st0_args a b x
  have hret : (NoCompiler.ISA.RV64.Rel.Lowered.machU u).retOk ((NoCompiler.ISA.RV64.Rel.Lowered.machU u).reg (st0 a b x) 1) := by
    show aligned (Rel.regN (st0 a b x) 1) 4
    rw [h1]; decide
  have hout : ¬ Machine.Dom.mem DL 0 := by decide
  let ρ0 : Env := ⟨fun r => Rel.regN (st0 a b x) r, fun _ _ => 0, fun _ _ => 0, u⟩
  -- the original's run, by its contract
  obtain ⟨Pl, hPl, -, hsl⟩ := rqL_sem u hu6
  obtain ⟨nl, hnl⟩ := Core.Run.toN hl'
  rw [regionD] at hnl
  obtain ⟨ul, ml, hul, -, -, hpcl, -, hregl, -⟩ :=
    hsl (st0 a b x) l' nl rfl rfl hret (hPl ρ0 (.var 10) (.var 11) (.var 12) rfl) hnl
  have hl'u : l' = ul := runN_out hul (by
    show ¬ Machine.Dom.mem DL ul.pc
    have : ul.pc = Rel.regN (st0 a b x) 1 := hpcl
    rw [this, h1]; exact hout)
  have hL := hregl 10 (by decide)
  -- the candidate's run, by its contract
  obtain ⟨Pr, hPr, -, hsr⟩ := rqR0_sem
  obtain ⟨nr, hnr⟩ := Core.Run.toN hr'
  rw [regionD] at hnr
  obtain ⟨ur, mr, hur, -, -, hpcr, -, hregr, -⟩ :=
    hsr (st0 a b x) r' nr rfl rfl hret (hPr ρ0 (.var 10) (.var 11) (.var 12) rfl) hnr
  have hr'u : r' = ur := runN_out hur (by
    show ¬ Machine.Dom.mem DL ur.pc
    have : ur.pc = Rel.regN (st0 a b x) 1 := hpcr
    rw [this, h1]; exact hout)
  have hR := hregr 10 (by decide)
  have hag10 := hag.reg (some 10) (by decide)
  simp only [NoCompiler.ISA.RV64.Lowering.view_reg] at hag10
  subst hl'u hr'u
  simp only [callL, callR0, List.lookup, show (10 == 10) = true from rfl, NoCompiler.ISA.RV64.Rel.Lowered.machU] at hL hR
  change Rel.regN l' 10 = u 0 (Rel.regN (st0 a b x) 10) (Rel.regN (st0 a b x) 11)
    (Rel.regN (st0 a b x) 12) at hL
  change Rel.regN r' 10 = u 110 (Rel.regN (st0 a b x) 10) (Rel.regN (st0 a b x) 11)
    (Rel.regN (st0 a b x) 12) at hR
  rw [ha, hb, hx] at hL hR
  have e1 : Rel.regN l' 10 = Rel.regN r' 10 := by simpa [Rel.regN] using hag10
  have := hR.symm.trans (e1.symm.trans hL)
  simpa [u] using this

end Person.RqContract
