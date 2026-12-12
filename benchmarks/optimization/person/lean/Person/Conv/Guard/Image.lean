import Person.Conv.Guard.Basic
import Person.Conv.Guard.Spec
import Person.Conv.Guard.ImageMisaligned
import Person.Conv.Guard.ImageAligned
import Person.Conv.Guard.ImageAlignedRun
import NoCompiler.ISA.RV64.Rel.Replacement.Adapter
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The guard false, at the image's addresses

`guard_false_img`: entered at the placed patch (`0x10e000`) with the original's arguments, the
structures above the frames (`Hyp`), the guard false and the entry aligned (H-entry), the patch,
the guard and the trampoline run to `0x8d3ec`, and so does the original's first instruction from
`0x8d3e8`; the two ends agree on every register but `t0..t6` and on memory outside the 104 bytes
below the entry `sp`. The two checker runs (`Person.Conv.Guard.ImageMisaligned`/`Al`) by cases on the
alignment; the runs' existence from `runsWith`.
-/

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

theorem obsI_eq : certMisI.obs = certAlI.obs := by
  have h1 : certMisI.outs = certAlI.outs := by native_decide
  simp only [Cert.obs, h1]; rfl

theorem and_low {x : Word} {k : Nat} (hk : k < 64) (h : x.toNat % 2 ^ k = 0) :
    (BitVec.ofNat 64 (2 ^ k - 1) &&& x) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, Nat.and_comm]
  have e : (BitVec.ofNat 64 (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  rw [e, Nat.and_two_pow_sub_one_eq_mod, h]; rfl

theorem spAl_B {s : State} (h : aligned (s.reg Reg.sp) 16) : spAlT.B (entryEnv s) = true := by
  simp only [spAlT, Tm.B, Tm.eval, V.B, V.W, entryEnv, evalR, evalBr]
  have e : regN s 2 = s.reg Reg.sp := rfl
  have := and_low (k := 4) (x := s.reg Reg.sp) (by decide) h
  simp only [e]
  simp_all

theorem raAl_B {s : State} (h : aligned (s.reg Reg.ra) 4) : raAlT.B (entryEnv s) = true := by
  simp only [raAlT, Tm.B, Tm.eval, V.B, V.W, entryEnv, evalR, evalBr]
  have e : regN s 1 = s.reg Reg.ra := rfl
  have := and_low (k := 2) (x := s.reg Reg.ra) (by decide) h
  simp only [e]
  simp_all

/-- The pointers the guard reads through, each aligned, from `alignedT`. -/
theorem ptrAl_B {s : State} (h : alignedT.B (entryEnv s) = true) :
    ∀ f ∈ ptrAlT, f.B (entryEnv s) = true := by
  rw [al_eq] at h
  simp only [alTm, Tm.B, Tm.eval, V.B, V.W, V.M, entryEnv, evalR, evalBr] at h
  simp only [ptrAlT, List.map, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Tm.B, Tm.eval, V.B, V.W, V.M, entryEnv, evalR, evalBr]
  bv_decide

/-- The run certificates' entry facts from the checks' and the alignment. -/
theorem runPre {X : Cert} {s : State} (hp : X.Pre s) (hsp : aligned (s.reg Reg.sp) 16)
    (hra : aligned (s.reg Reg.ra) 4) : ({ X with pre := X.pre ++ [spAlT, raAlT] } : Cert).Pre s := by
  intro f hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | rfl | rfl
  · exact hp f hf
  · exact spAl_B hsp
  · exact raAl_B hra

theorem codeA_instr : codeA.instr eA = some (.iop .addi 2 2 0xea0#12) := by native_decide

/-- The original's first instruction, `addi sp, sp, -352`, from `s` at `0x8d3e8`. -/
def stepA (s : State) : State := (s.setReg 2 (evalI .addi (s.reg 2) (BitVec.signExtend 64 0xea0#12))).setPc (eA + 4)

theorem stepA_pc (s : State) : (stepA s).pc = 0x8d3ec#64 := by
  simp [stepA, NoCompiler.ISA.RV64.State.setPc, eA]

theorem codeA_run {s j : State} (hpc : s.pc = eA) (hl : s.exit = none) (h : Run codeA DA s j) :
    j = stepA s := by
  rw [run_iff_core] at h
  cases h with
  | done hn => exact absurd ⟨by rw [hpc]; decide, hl⟩ hn
  | @step _ s1 _ hin st rest =>
    have e : s1 = stepA s := by
      cases st with
      | exec hl' hi hok hx =>
        rw [hpc, codeA_instr] at hi
        cases hi
        unfold exec at hx
        dsimp only at hx
        have h1 := (Option.some.inj hx).symm
        rw [hpc] at h1
        exact h1
      | sys _ hi _ _ =>
        rw [hpc, codeA_instr] at hi; cases hi
    subst e
    cases rest with
    | done _ => rfl
    | step hin' _ _ =>
      exact absurd hin'.1 (by rw [stepA_pc s]; decide)

/-- **The guard false, at the image.** -/
theorem guard_false_img (s : State) (hpc : s.pc = eI) (hent : RelEntry DI DA s) (hh : Hyp s)
    (hg : ¬ Guard s) (hsp : aligned (s.reg Reg.sp) 16) (hra : aligned (s.reg Reg.ra) 4) :
    ∃ g j, Run codeI DI s g ∧ Run codeA DA (s.setPc eA) j ∧ certAlI.obs.Eq s g j := by
  obtain ⟨j, hj⟩ := runsWith_sound (decArithWith_sound (refutesT_sound certA.table certA.search))
    runs_A (s := s.setPc eA) rfl hent.live hent.retR hent.retAligned (fun f hf => by cases hf)
  by_cases ha : alignedT.B (entryEnv s) = true
  · have hpre : certAlI.Pre s := by
      intro f hf
      change f ∈ certAl.pre at hf
      rw [al_pre] at hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | rfl | rfl
      · exact hh f hf
      · exact ha
      · cases h : okZeroT.B (entryEnv s)
        · exact absurd ⟨ha, h⟩ hg
        · rfl
    have hrp : runAlI.Pre s := by
      intro f hf
      change f ∈ certAlI.pre ++ [spAlT, raAlT] ++ ptrAlT at hf
      rw [List.mem_append] at hf
      rcases hf with hf | hf
      · exact runPre hpre hsp hra f hf
      · exact ptrAl_B ha f hf
    obtain ⟨g, hgr⟩ := runsWith_sound (decArithWith_sound (refutesT_sound runAlI.table
      runAlI.search)) runs_AlI hpc hent.live hent.retL hent.retAligned hrp
    exact ⟨g, j, hgr, hj, partial_equiv_AlI s g j hpc hent hpre hgr hj⟩
  · have hpre : certMisI.Pre s := by
      intro f hf
      change f ∈ certMis.pre at hf
      rw [mis_pre] at hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | rfl
      · exact hh f hf
      · show (!(alignedT.B (entryEnv s))) = true
        simpa using ha
    obtain ⟨g, hgr⟩ := runsWith_sound (decArithWith_sound (refutesT_sound runMisI.table
      runMisI.search)) runs_MisI hpc hent.live hent.retL hent.retAligned (runPre hpre hsp hra)
    exact ⟨g, j, hgr, hj, obsI_eq ▸ partial_equiv_MisI s g j hpc hent hpre hgr hj⟩

end Person.ConvGuard
