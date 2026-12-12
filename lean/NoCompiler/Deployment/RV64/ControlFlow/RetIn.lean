import NoCompiler.Deployment.RV64.Liveness.DeadEntry
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# The candidate's run with registers dead through its `ret`

`regionInOk` asks that nothing be dead after a dynamic jump of the candidate (its target might lie
in the region). A candidate whose words keep `ra` and `sp` and reach in-region targets only at
4-aligned offsets (`regionOk` over its own image) leaves by `ret` to the entry's `ra`, outside the
region: registers dead at its entry and left untouched may stay dead through the `ret`.

- `inStepOkR`, `regionInOkR`: `inStepOk` without the condition at a dynamic jump.
- `InCongrE`: the candidate's run from its entry, in a state agreeing with another as `K` allows
  there, whose `ra` is 4-aligned and outside the region, is matched, the ends agreeing on `V`.
- `inCongrE_of_regionInOk` (the plain scan) and `inCongrE_of_ret` (the scan without the jump
  condition over the candidate's own map `Kc`, which may differ from `K` inside the region, and
  `regionOk` over the candidate's words).
-/

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Mixed (Image Width Operation decodeFetched)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv)

/-- `inStepOk` with nothing asked after a dynamic jump but the observed registers. -/
def inStepOkR (fetch : Word → Option (Width × BitVec 32)) (K : DeadMap)
    (V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool) (pc : Word) : Bool :=
  match fetch pc with
  | none => true
  | some raw =>
    match decodeFetched raw with
    | none => true
    | some op =>
      match postAtA fetch K pc with
      | none => false
      | some a =>
        fAll a.2 && vLe V a.1 &&
          match staticSuccs pc raw.1 op with
          | some L => L.all fun q => vLe (vAt K q) a.1
          | none => true

def regionInOkR (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap)
    (V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool) : Bool :=
  dAll D (inStepOkR fetch K V)

theorem inStepR_spec {fetch : Word → Option (Width × BitVec 32)} {K : DeadMap}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} {pc : Word} (h : inStepOkR fetch K V pc = true)
    {raw : Width × BitVec 32} {op : Operation} (hf : fetch pc = some raw)
    (hd : decodeFetched raw = some op) :
    ∃ a, postAtA fetch K pc = some a ∧ (∀ f, a.2 f = true) ∧
      (∀ r, V r = true → a.1 r = true) ∧
      ∀ L, staticSuccs pc raw.1 op = some L → ∀ q ∈ L, ∀ r, vAt K q r = true → a.1 r = true := by
  unfold inStepOkR at h
  rw [hf] at h; simp only at h; rw [hd] at h; simp only at h
  cases hp : postAtA fetch K pc with
  | none => rw [hp] at h; cases h
  | some a =>
    rw [hp] at h; simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hF, hV⟩, hs⟩ := h
    refine ⟨a, rfl, flagBit_all _ hF, fun r hr => vLe_sound hV r hr, fun L hL q hq r hr => ?_⟩
    rw [hL] at hs
    exact vLe_sound (List.all_eq_true.mp hs q hq) r hr

theorem inStepR_noEcall {fetch : Word → Option (Width × BitVec 32)} {K : DeadMap}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} {pc : Word} (h : inStepOkR fetch K V pc = true) :
    fetch pc ≠ some (.ordinary, 0x00000073) := by
  intro hf
  have hd : decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) := by decide
  obtain ⟨a, hp, _⟩ := inStepR_spec h hf hd
  unfold postAtA at hp
  rw [hf] at hp; simp only at hp; rw [hd] at hp; simp at hp

/-- A static successor of a `regionOk` word inside the region is 4-aligned from `e`. -/
theorem regionOk_succ_al {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {e pc : Word}
    (hr : regionOk fetch D e pc = true) {raw : Width × BitVec 32} {op : Operation}
    (hf : fetch pc = some raw) (hd : decodeFetched raw = some op) {L : List Word}
    (hL : staticSuccs pc raw.1 op = some L) {q : Word} (hq : q ∈ L) (hD : D.mem q) :
    (q - e).toNat % 4 = 0 := by
  unfold regionOk at hr
  rw [hf] at hr
  obtain ⟨wd, w⟩ := raw
  cases wd with
  | compressed => simp at hr
  | ordinary =>
    simp only at hr hd hL
    rw [hd] at hr
    cases op with
    | integer i =>
      simp only [Bool.and_eq_true] at hr
      obtain ⟨_, hs⟩ := hr
      rw [hL] at hs
      have := List.all_eq_true.mp hs q hq
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
      exact this.resolve_left (fun h => h hD)
    | _ => simp at hr

variable (E : SysEnv) (img : Image) in
/-- **The candidate's run with dead registers, from its entry, whose `ra` leaves the region**. -/
def InCongrE (D : Dom) (e : Word) (K : DeadMap) (V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool) : Prop :=
  ∀ {s s' t : NoCompiler.ISA.RV64.Mixed.State}, Core.Run (stepM E img) (fun u => inDom D u.integer) s s' →
    inDom D s.integer → s.integer.pc = e → aligned (s.integer.reg Reg.ra) 4 →
    ¬ D.mem (s.integer.reg Reg.ra) → AgV (vAt K s.integer.pc) (fun _ => False) s t →
    ∃ t', Core.Run (stepM E img) (fun u => inDom D u.integer) t t' ∧
      AgV V (fun _ => False) s' t'

theorem inCongrE_of_regionInOk {E : SysEnv} {img : Image} {D : Dom} {e : Word} {K : DeadMap}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} (hscan : regionInOk img.fetch D K V = true) :
    InCongrE E img D e K V :=
  fun run hin _ _ _ ag => run_congrIn hscan run hin ag

/-- The candidate's run under the scan without the jump condition, from any 4-aligned pc. -/
theorem run_congrInR {E : SysEnv} {img : Image} {D : Dom} {e : Word} {K : DeadMap}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} (hscan : regionInOkR img.fetch D K V = true)
    (hreg : ∀ pc, D.mem pc → (pc - e).toNat % 4 = 0 → regionOk img.fetch D e pc = true)
    {s s' t : NoCompiler.ISA.RV64.Mixed.State} (run : Core.Run (stepM E img) (fun u => inDom D u.integer) s s') :
    inDom D s.integer → (s.integer.pc - e).toNat % 4 = 0 → aligned (s.integer.reg Reg.ra) 4 →
    ¬ D.mem (s.integer.reg Reg.ra) → AgV (vAt K s.integer.pc) (fun _ => False) s t →
    ∃ t', Core.Run (stepM E img) (fun u => inDom D u.integer) t t' ∧
      AgV V (fun _ => False) s' t' := by
  induction run generalizing t with
  | done hn => intro hin; exact absurd hin hn
  | @step x x1 y hin st rest ih =>
    intro _ hal hra4 hraD ag
    have hok := dAll_mem hscan hin.1
    have htin : inDom D t.integer := (inDom_of_agV ag).mp hin
    have hr := hreg _ hin.1 hal
    obtain ⟨hra', hcase⟩ := region_step hr hra4 st
    rcases st with sm | ⟨hf, _, _⟩
    · cases hsm : sm with
      | @exec raw op f d live allowed run =>
        obtain ⟨a, hp, hF, hV, hcov⟩ := inStepR_spec hok f d
        have miss : ∀ raw' op', img.fetch x.integer.pc = some raw' →
            decodeFetched raw' = some op' →
            ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw'.1, op') x, MissesRd (fun _ => False) e := by
          intro _ _ _ _ e _
          cases e with
          | rd => intro _ _ h; exact h
          | wr => trivial
        by_cases h1 : inDom D x1.integer
        · -- inside: a static successor (a `ret` lands at `ra`, outside)
          have hsL : ∃ L, staticSuccs x.integer.pc raw.1 op = some L ∧ x1.integer.pc ∈ L := by
            rcases hcase with hret | ⟨raw', op', L, f', d', hL, hm⟩
            · exact absurd (hret ▸ h1.1) hraD
            · rw [f] at f'; cases f'; rw [d] at d'; cases d'; exact ⟨L, hL, hm⟩
          obtain ⟨L, hL, hm⟩ := hsL
          obtain ⟨t1, st1, ag1⟩ := step_congr_postW (W := vAt K x1.integer.pc) sm hp hF
            (fun r hr => hcov L hL _ hm r hr) miss ag
          obtain ⟨t', run', ag'⟩ := ih h1 (regionOk_succ_al hr f d hL hm h1.1)
            (by rw [hra']; exact hra4) (by rw [hra']; exact hraD) ag1
          exact ⟨t', .step htin (stepM_of_step st1) run', ag'⟩
        · obtain ⟨t1, st1, ag1⟩ := step_congr_postW (W := V) sm hp hF hV miss ag
          cases rest with
          | done _ =>
            exact ⟨t1, .step htin (stepM_of_step st1)
              (.done fun h => h1 ((inDom_of_agV ag1).mpr h)), ag1⟩
          | step h _ _ => exact absurd h h1
    · exact absurd hf (inStepR_noEcall hok)

/-- **The scan without the jump condition** over the candidate's own map `Kc` (no fewer dead
    registers at the entry than `K`), with `regionOk` over the candidate's words. -/
theorem inCongrE_of_ret {E : SysEnv} {img : Image} {D : Dom} {e : Word} {K Kc : DeadMap}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} (hscan : regionInOkR img.fetch D Kc V = true)
    (hreg : ∀ pc, D.mem pc → (pc - e).toNat % 4 = 0 → regionOk img.fetch D e pc = true)
    (hle : ∀ r, vAt Kc e r = true → vAt K e r = true) :
    InCongrE E img D e K V := fun run hin hpc hra4 hraD ag =>
  run_congrInR hscan hreg run hin (by rw [hpc]; simp) hra4 hraD
    (agV_mono (fun r h => by rw [hpc] at h ⊢; exact hle r h) ag)

end NoCompiler.Deployment.RV64
