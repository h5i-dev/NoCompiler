import NoCompiler.Deployment.RV64.Liveness.DeadRegion
open NoCompiler.ISA.RV64

/-!
# A run that never re-enters a region

`noReenter`: a run of the original from a reached state outside a region `D`, staying in a
domain `Dr`, never reaches `D` — when `D` is entered only at its entry (H-cfi), its entry is
reached by a dynamic jump only from listed call sites (H-call) none of which is in `Dr`, and the
words of `Dr` outside `D` are neither `ecall`s nor have a static successor in `D` (`succOutB`,
a scan). For a hot patch's fallback: the original's body, run after the patch, never runs the
patch's bytes again.
-/
namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Mixed (Image Width Operation decodeFetched)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv)

/-- The word at `pc`, if it is fetched and decodes, is not an `ecall` and has no static
    successor in `D` (no step starts where nothing is fetched or decoded). -/
def succOutB (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (pc : Word) : Bool :=
  match fetch pc with
  | none => true
  | some raw =>
    match decodeFetched raw with
    | none => true
    | some op =>
      !decide (op = .integer .ecall) &&
        match staticSuccs pc raw.1 op with
        | some L => L.all fun q => !decide (D.mem q)
        | none => true

theorem noReenter {E : SysEnv} {imgL : Image} {P Dr D : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State} {e : Word}
    {C : List Word} (hcfi : CfiHyp E imgL P s0 D e) (hcall : CallHyp E imgL P s0 D e C)
    (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (hscan : ∀ pc, Dr.mem pc → ¬ D.mem pc → succOutB imgL.fetch D pc = true)
    (hC : ∀ c ∈ C, ¬ Dr.mem c) :
    ∀ {a u : NoCompiler.ISA.RV64.Mixed.State}, ReachedM E imgL P s0 a → ¬ D.mem a.integer.pc →
      ReachedM E imgL Dr a u → inP Dr u → ¬ D.mem u.integer.pc := by
  intro a u reach ha run hu
  induction run with
  | refl => exact ha
  | @step x y z hx st rest ih =>
    have hy : inP Dr y := by
      cases rest with
      | refl => exact hu
      | step h _ _ => exact h
    apply ih (reach.trans (.step ⟨hsub _ hx.1, hx.2⟩ st (.refl _))) ?_ hu
    intro hyD
    have hye : y.integer.pc = e := hcfi.2 x y reach ⟨hsub _ hx.1, hx.2⟩ ha st hy.2 hyD
    have hs := hscan _ hx.1 ha
    unfold succOutB at hs
    cases hf : imgL.fetch x.integer.pc with
    | none =>
      rcases st with sm | ⟨fe, _, _⟩
      · cases sm with
        | exec f => rw [hf] at f; cases f
      · rw [hf] at fe; cases fe
    | some raw =>
      rw [hf] at hs; simp only at hs
      cases hd : decodeFetched raw with
      | none =>
        rcases st with sm | ⟨fe, _, _⟩
        · cases sm with
          | exec f d => rw [hf] at f; cases f; rw [hd] at d; cases d
        · rw [hf] at fe; cases fe
          have hde : decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) := by decide
          rw [hde] at hd; cases hd
      | some op =>
        rw [hd] at hs; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hs
        obtain ⟨hne, hL⟩ := hs
        cases hsL : staticSuccs x.integer.pc raw.1 op with
        | some L =>
          rw [hsL] at hL
          rcases st with sm | ⟨fe, _, _⟩
          · have hm := step_succ sm hf hd hsL
            have := List.all_eq_true.mp hL _ hm
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
            exact this hyD
          · rw [hf] at fe; cases fe
            have hde : decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) := by decide
            rw [hde] at hd; cases hd; exact hne rfl
        | none =>
          have hxC := hcall x y reach ⟨hsub _ hx.1, hx.2⟩ ha st hy.2 hye
            (fun raw' op' f' d' => by
              rw [hf] at f'; cases f'; rw [hd] at d'; cases d'; exact hsL)
          exact hC _ hxC hx.1

end NoCompiler.Deployment.RV64
