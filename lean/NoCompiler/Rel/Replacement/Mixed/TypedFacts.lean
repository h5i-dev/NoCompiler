import NoCompiler.Rel.Replacement.Mixed.Entry
import NoCompiler.Typed.Checker.Soundness.CallStep

namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Rel NoCompiler.Typed

/-- The typed register-target invariant bounds an actual mixed hardware step at a register call. -/
theorem typed_call_target {f : Typed.Fn} {T : TokEnv} {P Q : Perm} {entry : State}
    {ι₀ ι : Val} {F : TokFp} {S : STy} {k : Nat} {img : RV64Mixed.Image}
    {s t : RV64Mixed.State} {raw : RV64Mixed.Width × BitVec 32}
    {rs : Reg} {off : BitVec 12} {targets : List Word}
    (inv : Inv f T P entry ι₀ S s.integer ι F)
    (hTarget : f.regTgt k S rs off = some (.words targets))
    (hf : img.fetch s.integer.pc = some raw)
    (hd : RV64Mixed.decodeFetched raw = some (.integer (.jalr 1 rs off)))
    (step : RV64Mixed.Step img Q s t) : t.integer.pc ∈ targets := by
  obtain ⟨raw', op, hf', hd', _, run⟩ := step_inv step
  have hr : raw' = raw := Option.some.inj (hf'.symm.trans hf)
  subst raw'
  have ho : op = .integer (.jalr 1 rs off) := Option.some.inj (hd'.symm.trans hd)
  subst op
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp run
  rw [(execInteger_jalr hu).1]
  exact (f.regTgt_sound inv hTarget).1

/-- An aligned typed entry and an aligned frame depth give alignment at the current point. -/
theorem typed_sp_aligned {f : Typed.Fn} {T : TokEnv} {P : Perm} {entry s : State}
    {ι₀ ι : Val} {F : TokFp} {S : STy}
    (inv : Inv f T P entry ι₀ S s ι F) (depth : S.depth % 16 = 0) :
    aligned (s.reg Reg.sp) 16 := by
  rw [inv.sp]
  have h := inv.spAl
  simp only [aligned, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end NoCompiler.Rel.ReplaceMixed
