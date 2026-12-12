import NoCompiler.Deployment.RV64.Sys
import NoCompiler.Deployment.RV64.ControlFlow.Cfi
open NoCompiler.ISA.RV64.Rel

/-!
# Lockstep of two images that differ only in a zone the original never runs or reads

Two images that fetch the same outside a changed region `C`, started in mixed states equal but
for memory in a zone `Z` (`AgM Z`), run in lockstep (one step each, `AgM Z` kept) while the
original's pc stays outside `C`, its reads miss `Z`, and its system calls' footprints miss `Z`
(the environment is local: `EnvLocal`). Uses `step_congrM` (hardware steps) and the environment's
locality (`ecall`s).

- `lockstep_step`: one step;
- `lockstep_steps`: along any original run whose states stay outside `C` (from any related pair;
  e.g. the prefix of a run up to the entry of a replaced function);
- `lockstep_refine`: whole program, when no reached state is in `C`: total refinement with
  `AgM Z` at the end;
- `avoid_of_cfi`: "no reached state in `C`" from H-cfi with an entry outside `C` (so from the
  image scan `cfiHyp_of_scanR` / `scanR_of_avoid` and H-dyn).

The start: two files with the same program headers and entry, equal bytes outside `Z`, loaded
with coupled handoffs (same stack layout, auxiliary vector and registers), start in states
`AgM Z` (`NoCompiler.Deployment.RV64.Elf.agm_initial`). The same program headers also give the same initial
break, so one environment `E` answers both (`brk` included). Example (docs/specification/replacement.md):
person's conv candidate placed in `__libc_freeres_fn` (`--place 0xdc344`).
-/
namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Mixed (Image Width Operation decodeFetched)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv)

section
variable {E : SysEnv} {imgL imgR : Image}

/-- **One lockstep step**: a step of the left image at a pc outside `C`, whose reads miss `Z` and,
    at an `ecall`, whose call footprint misses `Z`, is matched by one step of the right image from
    a state equal but for memory in `Z`. -/
theorem lockstep_step {C : Dom} {Z : Word → Prop} {foot : NoCompiler.ISA.RV64.State → Word → Prop}
    (hloc : EnvLocal E foot) (hfetch : ∀ pc, ¬ C.mem pc → imgL.fetch pc = imgR.fetch pc)
    {l l' r : NoCompiler.ISA.RV64.Mixed.State} (hC : ¬ C.mem l.integer.pc)
    (hmiss : ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) l, MissesRd Z e)
    (hsys : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073) →
      ∀ x, foot l.integer x → ¬ Z x)
    (ag : AgM Z l r) (st : stepM E imgL l l') : ∃ r', stepM E imgR r r' ∧ AgM Z l' r' := by
  rcases st with sm | ⟨f, hl, rfl⟩
  · obtain ⟨r', sr, ag'⟩ := step_congrM sm (hfetch _ hC) hmiss ag
    exact ⟨r', .inl sr, ag'⟩
  · obtain ⟨agz, hfp⟩ := agm_iff.mp ag
    refine ⟨{ r with integer := E.next r.integer }, .inr ⟨?_, ?_, rfl⟩, ?_⟩
    · rw [← agm_pc ag, ← hfetch _ hC]; exact f
    · rw [← agm_exit ag]; exact hl
    · exact agm_iff.mpr ⟨hloc Z _ _ agz (hsys f), hfp⟩

/-- Running in `P` with the pc outside `C`. -/
def Outside (P C : Dom) (u : NoCompiler.ISA.RV64.Mixed.State) : Prop := inP P u ∧ ¬ C.mem u.integer.pc

theorem outside_congr {P C : Dom} {Z : Word → Prop} {l r : NoCompiler.ISA.RV64.Mixed.State} (ag : AgM Z l r) :
    Outside P C l ↔ Outside P C r := by
  unfold Outside inP inDom; rw [agm_exit ag, agm_pc ag]

private theorem lockstep_aux {P C : Dom} {Z : Word → Prop} {foot : NoCompiler.ISA.RV64.State → Word → Prop}
    (hloc : EnvLocal E foot) (hfetch : ∀ pc, ¬ C.mem pc → imgL.fetch pc = imgR.fetch pc) :
    ∀ {a l : NoCompiler.ISA.RV64.Mixed.State}, Core.Steps (stepM E imgL) (Outside P C) a l → ∀ b,
      (∀ u, Core.Steps (stepM E imgL) (Outside P C) a u → Outside P C u → ∀ raw op,
        imgL.fetch u.integer.pc = some raw → decodeFetched raw = some op →
        ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) u, MissesRd Z e) →
      (∀ u, Core.Steps (stepM E imgL) (Outside P C) a u → Outside P C u →
        imgL.fetch u.integer.pc = some (.ordinary, 0x00000073) → ∀ x, foot u.integer x → ¬ Z x) →
      AgM Z a b → ∃ r, Core.Steps (stepM E imgR) (Outside P C) b r ∧ AgM Z l r := by
  intro a l run
  induction run with
  | refl => exact fun b _ _ ag => ⟨b, .refl _, ag⟩
  | step hin st _ ih =>
    intro b hmiss hsys ag
    obtain ⟨b1, sb, ag1⟩ := lockstep_step hloc hfetch hin.2 (hmiss _ (.refl _) hin)
      (hsys _ (.refl _) hin) ag st
    obtain ⟨r, rr, agr⟩ := ih b1 (fun u h => hmiss u (.step hin st h))
      (fun u h => hsys u (.step hin st h)) ag1
    exact ⟨r, .step ((outside_congr ag).mp hin) sb rr, agr⟩

/-- **Lockstep along a run outside `C`**: every run of the left image from `a` whose states (but
    the last) run in `P` outside `C`, read outside `Z` and call the environment with footprints
    outside `Z`, is matched step for step by a run of the right image from any `b` equal to `a`
    but for memory in `Z`; the ends are again equal but for memory in `Z`. -/
theorem lockstep_steps {P C : Dom} {Z : Word → Prop} {foot : NoCompiler.ISA.RV64.State → Word → Prop}
    (hloc : EnvLocal E foot) (hfetch : ∀ pc, ¬ C.mem pc → imgL.fetch pc = imgR.fetch pc)
    {a b : NoCompiler.ISA.RV64.Mixed.State}
    (hmiss : ∀ u, Core.Steps (stepM E imgL) (Outside P C) a u → Outside P C u → ∀ raw op,
      imgL.fetch u.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) u, MissesRd Z e)
    (hsys : ∀ u, Core.Steps (stepM E imgL) (Outside P C) a u → Outside P C u →
      imgL.fetch u.integer.pc = some (.ordinary, 0x00000073) → ∀ x, foot u.integer x → ¬ Z x)
    (ag : AgM Z a b) :
    ∀ l, Core.Steps (stepM E imgL) (Outside P C) a l →
      ∃ r, Core.Steps (stepM E imgR) (Outside P C) b r ∧ AgM Z l r :=
  fun _ run => lockstep_aux hloc hfetch run b hmiss hsys ag

variable {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}

/-- **No reached state in `C`** from H-cfi with the entry outside `C`: the start is not in `C`
    and no step from a reached state outside `C` lands in `C`. -/
theorem avoid_of_cfi {C : Dom} {e : Word} (hcfi : CfiHyp E imgL P s0 C e) (he : ¬ C.mem e) :
    ∀ l, ReachedM E imgL P s0 l → inP P l → ¬ C.mem l.integer.pc := by
  have notIn : ∀ u, AtEntry C e u → inP P u → ¬ C.mem u.integer.pc :=
    fun u hat hu hC => he (hat hu.2 hC ▸ hC)
  have key : ∀ a b, Core.Steps (stepM E imgL) (inP P) a b → ReachedM E imgL P s0 a →
      AtEntry C e a → AtEntry C e b := by
    intro a b run
    induction run with
    | refl => exact fun _ h => h
    | step hin st _ ih =>
      intro reach hat
      exact ih (reach.trans (.step hin st (.refl _)))
        (hcfi.2 _ _ reach hin (notIn _ hat hin) st)
  exact fun l reach hl => notIn l (key s0 l reach (.refl _) hcfi.1) hl

/-- **Whole-program lockstep**: when no reached state of the left image is in `C`, reached states
    read outside `Z` and their system calls' footprints miss `Z`, a terminating left program is
    totally refined by the right one from any start equal but for memory in `Z`; the final
    states are equal but for memory in `Z`. -/
theorem lockstep_refine {C : Dom} {Z : Word → Prop} {foot : NoCompiler.ISA.RV64.State → Word → Prop}
    {t0 : NoCompiler.ISA.RV64.Mixed.State}
    (hloc : EnvLocal E foot) (hfetch : ∀ pc, ¬ C.mem pc → imgL.fetch pc = imgR.fetch pc)
    (havoid : ∀ l, ReachedM E imgL P s0 l → inP P l → ¬ C.mem l.integer.pc)
    (hmiss : MissHypM E imgL P s0 C Z) (hsys : SysMissHyp E imgL P s0 foot Z)
    (ag0 : AgM Z s0 t0) (hterm : Core.Exec (stepM E imgL) (inP P) (fun _ => True) s0) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (fun l r => ReachedM E imgL P s0 l ∧ AgM Z l r) s0 t0 := by
  have sim : Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (fun l r => ReachedM E imgL P s0 l ∧ AgM Z l r)
      (fun l r => ReachedM E imgL P s0 l ∧ AgM Z l r) :=
    { dom := fun l r h => by unfold inP inDom; rw [agm_exit h.2, agm_pc h.2]
      final := fun _ _ h _ => h
      seg := fun l r hi hl => by
        obtain ⟨reach, ag⟩ := hi
        refine ⟨(· = l), fun u => u = r ∧ ¬ stepM E imgR r r, rfl, fun _ h => h ▸ hl,
          fun _ h => ?_, fun l' run => ?_⟩
        · rw [h.1]; unfold inP inDom; rw [← agm_exit ag, ← agm_pc ag]; exact hl
        obtain ⟨st, _⟩ := NoCompiler.ISA.RV64.Rel.Replacement.Untyped.run_eq_single run rfl
        have hC := havoid l reach hl
        obtain ⟨r', sr, ag'⟩ := lockstep_step hloc hfetch hC (hmiss l reach hl hC)
          (fun f => hsys l reach f hl.2) ag st
        exact ⟨r', single_right (stepM_det E imgR _) sr,
          reach.trans (.step hl st (.refl _)), ag'⟩ }
  exact sim.totalRefine (stepM_det E imgR _) ⟨.refl _, ag0⟩ hterm

end

end NoCompiler.Deployment.RV64
