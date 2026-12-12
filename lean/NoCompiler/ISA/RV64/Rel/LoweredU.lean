import NoCompiler.ISA.RV64.Rel.LoweredSound
open NoCompiler.ISA.RV64

/-!
RV64 as a machine of the generic relational checker with a chosen interpretation `u` of the
uninterpreted functions (`Tm.uf`): `machU u` is `mach` but for `uf`. The RV64 symbolic step never
builds a `Tm.uf`, so `symU u : Gen.Sym (machU u) isa` holds for every `u`. A call contract
(`Gen.CallC`) names its callee's results `uf k`; `u k` is the function they stand for.
-/
namespace NoCompiler.ISA.RV64.Rel.Lowered
open NoCompiler.Rel

/-- `mach` with the uninterpreted functions read as `u`. -/
def machU (u : Nat → Word → Word → Word → Word) : Gen.Mach := { mach with uf := u }

theorem symU (u : Nat → Word → Word → Word → Word) : Gen.Sym (machU u) isa where
  ra_lt := sym.ra_lt
  sp_lt := sym.sp_lt
  inDom_iff := sym.inDom_iff
  cutOk_sound := sym.cutOk_sound
  calls_ok := sym.calls_ok
  sound c ld ρ σ s s' p hld hrep hpc hret _ hstep := by
    have hsp : s.pc = p := by
      have := hrep.1
      rw [hpc] at this
      exact this
    show Gen.Covers mach 1 ρ s' (symL c ld p σ)
    cases hstep with
    | exec _ hi _ hx =>
      rw [hsp] at hi
      simp only [symL, hi]
      exact stepL_sound hld hrep hsp hret hx
    | sys _ hi _ _ =>
      rw [hsp] at hi
      simp only [symL, hi, stepL]
      trivial

/-- Runs of `machU u` are runs of `mach`. -/
theorem machU_step (u : Nat → Word → Word → Word → Word) : (machU u).step = mach.step := rfl

end NoCompiler.ISA.RV64.Rel.Lowered
