import NoCompiler.Deployment.RV64.Liveness.DeadX
import NoCompiler.ISA.RV64.Typed.Checker.Soundness.CallStep
open NoCompiler.ISA.RV64

open NoCompiler.Logic hiding Cert

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel NoCompiler.Typed NoCompiler.ISA.RV64.Typed

/-- The typed register-target invariant bounds an actual mixed hardware step at a register call. -/
theorem typed_call_target_and_link {f : ISA.RV64.Typed.Fn} {T : TokEnv} {P Q : Perm} {entry : State}
    {ι₀ ι : Val} {F : TokFp} {S : STy} {k : Nat} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {raw : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32}
    {rs : Reg} {off : BitVec 12} {targets : List Word}
    (inv : Inv f T P entry ι₀ S s.integer ι F)
    (hTarget : f.regTgt k S rs off = some (.words targets))
    (hf : img.fetch s.integer.pc = some raw)
    (hd : NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some (.integer (.jalr 1 rs off)))
    (step : NoCompiler.ISA.RV64.Mixed.Step img Q s t) :
    t.integer.pc ∈ targets ∧ t.integer.reg Reg.ra = s.integer.pc + raw.1.bytes := by
  obtain ⟨raw', op, hf', hd', _, run⟩ := step_inv step
  have hr : raw' = raw := Option.some.inj (hf'.symm.trans hf)
  subst raw'
  have ho : op = .integer (.jalr 1 rs off) := Option.some.inj (hd'.symm.trans hd)
  subst op
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨ht, hl⟩ := execInteger_jalr hu
  exact ⟨ht ▸ (f.regTgt_sound inv hTarget).1, hl (by decide)⟩

/-- An aligned typed entry and an aligned frame depth give alignment at the current point. -/
theorem typed_sp_aligned {f : ISA.RV64.Typed.Fn} {T : TokEnv} {P : Perm} {entry s : State}
    {ι₀ ι : Val} {F : TokFp} {S : STy}
    (inv : Inv f T P entry ι₀ S s ι F) (depth : S.depth % 16 = 0) :
    aligned (s.reg Reg.sp) 16 := by
  rw [inv.sp]
  have h := inv.spAl
  simp only [aligned, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The typed target invariant also suffices for register agreement when the dead map accepts
each target the checker supplies. -/
theorem typed_call_dead_edge {f : ISA.RV64.Typed.Fn} {T : TokEnv} {P Q : Perm} {entry : State}
    {ι₀ ι : Val} {F : TokFp} {S : STy} {k : Nat} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {s t : NoCompiler.ISA.RV64.Mixed.State} {raw : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32}
    {rs : Reg} {off : BitVec 12} {targets : List Word} {K : DeadMap}
    (inv : Inv f T P entry ι₀ S s.integer ι F)
    (hTarget : f.regTgt k S rs off = some (.words targets))
    (hf : img.fetch s.integer.pc = some raw)
    (hd : NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some (.integer (.jalr 1 rs off)))
    (step : NoCompiler.ISA.RV64.Mixed.Step img Q s t)
    (safe : targets.all (fun pc => vLe (vAt K pc) (postV img.fetch K s.integer.pc)) = true) :
    vLe (vAt K t.integer.pc) (postV img.fetch K s.integer.pc) = true :=
  List.all_eq_true.mp safe _ (typed_call_target_and_link inv hTarget hf hd step).1

/-- A finished live hardware run of a typed function returns to the entry link and keeps a
caller's saved link word intact when all eight bytes are outside the callee's writable grant. -/
theorem typed_finished_call_link {c : Code} {D : Dom} {e : Word} {T : TokEnv} {signature : Sig}
    {a : Val × TokFp} {s t : State} {slot : Word}
    (meets : ISA.RV64.Typed.Meets c D e T signature) (entry : Entry D e s)
    (pre : (signature.spec T).pre a s) (loaded : c.Loaded s.mem)
    (protectedCode : Protected c ((signature.spec T).perm a s))
    (run : HwRun D s t) (finished : Final D t) (liveReturn : t.exit = none)
    (savedLink : ∀ i < 8, ¬ ((signature.spec T).perm a s).writable (slot + BitVec.ofNat 64 i)) :
    t.pc = s.reg Reg.ra ∧ read64 t.mem slot = read64 s.mem slot := by
  obtain ⟨done, frame⟩ := (VerifiedImg.frame meets a s entry pre).hw_final loaded protectedCode run finished
  have ret := done.resolve_right (fun h => h.1 liveReturn)
  exact ⟨ret.2.1, read64_congr fun i hi => frame _ (savedLink i hi)⟩

/-- Match a finished typed callee to the continuation belonging to its incoming call.
The run supplies the frame identity, so the continuation cannot come from a nested call. -/
theorem typed_finished_return_edge {c : Code} {D : Dom} {e : Word} {T : TokEnv} {signature : Sig}
    {a : Val × TokFp} {s t : State} {source : Word} {links : List (Word × Word × Word)}
    (meets : ISA.RV64.Typed.Meets c D e T signature) (entry : Entry D e s)
    (pre : (signature.spec T).pre a s) (loaded : c.Loaded s.mem)
    (protectedCode : Protected c ((signature.spec T).perm a s))
    (run : HwRun D s t) (finished : Final D t) (liveReturn : t.exit = none)
    (incoming : (source, e, s.reg Reg.ra) ∈ links) :
    (source, e, t.pc) ∈ links := by
  have done := (meets a s entry pre).hw_final loaded protectedCode run finished
  have ret := done.resolve_right (fun h => h.1 liveReturn)
  exact ret.2.1.symm ▸ incoming

end NoCompiler.Deployment.RV64
