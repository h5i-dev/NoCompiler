import NoCompiler.Deployment.RV64.Liveness.DeadRegionW
import NoCompiler.Deployment.RV64.Liveness.DeadStackScan
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# H-window from scans

`winHyp_of_scan`: the stack window at an in-place region's entry stays a window at each run's
end when the region leaves only by `ret` (`succsIn`), its words keep `sp` and `ra` (`regionOk`),
it is entered only from the call sites `S` (H-call), and its entry window is within the window at
each return site (`winLe`). With `execInteger_exit` and `region_step_full` (a region step keeps
`sp` and the exit status).
-/
namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Mixed (Image Width Operation decodeFetched)

theorem execInteger_exit {w : Width} {i : Instr} {u u' : NoCompiler.ISA.RV64.State}
    (h : NoCompiler.ISA.RV64.Mixed.execInteger w i u = some u') (hi : i ≠ .ecall) : u'.exit = u.exit := by
  unfold NoCompiler.ISA.RV64.Mixed.execInteger at h
  cases i <;> simp only at h <;> (try split at h) <;> (try split at h) <;>
    first
    | (cases h; simp)
    | (cases h)
    | exact absurd rfl hi
    | (obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
       simp [(exec_exit hv).1])
    | skip

/-- A region step (`regionOk`): `ra`, `sp` and the exit status kept; the next pc is the return
    address or a static successor. -/
theorem region_step_full {E : NoCompiler.ISA.RV64.Rel.Replacement.Context.SysEnv} {imgL : Image} {D : Dom} {e : Word}
    {l l' : NoCompiler.ISA.RV64.Mixed.State}
    (hr : regionOk imgL.fetch D e l.integer.pc = true) (hra4 : aligned (l.integer.reg Reg.ra) 4)
    (st : stepM E imgL l l') :
    l'.integer.reg Reg.sp = l.integer.reg Reg.sp ∧ l'.integer.exit = l.integer.exit ∧
    (l'.integer.pc = l.integer.reg Reg.ra ∨ ∃ raw op L, imgL.fetch l.integer.pc = some raw ∧
        decodeFetched raw = some op ∧ staticSuccs l.integer.pc raw.1 op = some L ∧
        l'.integer.pc ∈ L) := by
  have hpc := (region_step hr hra4 st).2
  refine ⟨?_, ?_, hpc⟩ <;> unfold regionOk at hr <;> rcases st with sm | ⟨f, _, _⟩
  rotate_left
  · rw [f] at hr; dsimp only at hr; rw [decode_ecall] at hr; simp [keepsRS] at hr
  rotate_left
  · rw [f] at hr; dsimp only at hr; rw [decode_ecall] at hr; simp [keepsRS] at hr
  all_goals
    obtain ⟨raw, op, f, d, _, run⟩ := step_inv sm
    rw [f] at hr
    obtain ⟨wd, w⟩ := raw
    cases wd with
    | compressed => simp at hr
    | ordinary =>
      simp only at hr
      rw [d] at hr
      cases op with
      | integer i =>
        simp only [Bool.and_eq_true] at hr
        obtain ⟨hk, _⟩ := hr
        simp only [NoCompiler.ISA.RV64.Mixed.exec] at run
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp run
        first
        | exact execInteger_reg hu (keepsRS_rd hk).2
        | exact execInteger_exit hu (by rintro rfl; simp [keepsRS] at hk)
      | _ => simp at hr

/-- A region word whose static successors stay in `D`: the region leaves only by `ret`. -/
def succsIn (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (pc : Word) : Bool :=
  match fetch pc with
  | some raw =>
    match decodeFetched raw with
    | some op =>
      match staticSuccs pc raw.1 op with
      | some L => L.all fun t => decide (D.mem t)
      | none => true
    | none => true
  | none => true

section
variable {E : NoCompiler.ISA.RV64.Rel.Replacement.Context.SysEnv} {imgL : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}

/-- **H-window from scans**: a region that leaves only by `ret` (`succsIn`), whose words keep `sp`
    and `ra` (`regionOk`), entered only from the call sites `S` (H-call), and whose entry window is
    within the window at each return site. -/
theorem winHyp_of_scan {D : Dom} {e e' : Word} {S : List Word} {St : StackMap}
    (hcfi : CfiHyp E imgL P s0 D e)
    (hscan : ∀ pc, cfiOk imgL.fetch D e' pc = true) (he' : ¬ D.mem e')
    (hreg : ∀ pc, D.mem pc → (pc - e).toNat % 4 = 0 → regionOk imgL.fetch D e pc = true)
    (hcalls : ∀ pc ∈ S, callOk imgL.fetch D pc = true)
    (h0 : EntInv D e s0) (h0r : RaInv D S s0)
    (hcall : CallHyp E imgL P s0 D e S) (hsp : CallSpHyp E imgL P s0 S)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hclosed : ∀ pc, D.mem pc → (pc - e).toNat % 4 = 0 → succsIn imgL.fetch D pc = true)
    (hwin : S.all (fun c => winLe (wAt St e) (wAt St (c + 4))) = true) :
    WinHyp E imgL P s0 St D e := by
  intro l l' reach heL run x hx
  have hpc : l.integer.pc = e := heL.pc
  have hsubL : ∀ w, inDom D w.integer → inP P w := fun _ h => ⟨hsub _ h.1, h.2⟩
  by_cases hin : inDom D l.integer
  · obtain ⟨u, -, su, hu, stu⟩ := run_lastStep run hin
    have keep : ∀ a b, Core.Steps (stepM E imgL) (fun w => inDom D w.integer) a b →
        ReachedM E imgL P s0 a → b.integer.reg Reg.sp = a.integer.reg Reg.sp := by
      intro a b s
      induction s with
      | refl => exact fun _ => rfl
      | @step a a1 b hD st rest ih =>
        intro ra
        obtain ⟨hal, _, hra4, _⟩ :=
          entInv_reached hcfi hscan he' hreg hcalls h0 hcall hsp ra hD.2 hD.1
        have h1 := region_step_full (hreg _ hD.1 hal) hra4 st
        have ra1 : ReachedM E imgL P s0 a1 := ra.trans (.step (hsubL _ hD) st (.refl _))
        exact (ih ra1).trans h1.1
    have ksp := keep l u su reach
    have reachu : ReachedM E imgL P s0 u := reach.trans (steps_mono hsubL su)
    obtain ⟨hal, _, hra4, _⟩ :=
      entInv_reached hcfi hscan he' hreg hcalls h0 hcall hsp reachu hu.2 hu.1
    obtain ⟨hsp', hex, hcase⟩ := region_step_full (hreg _ hu.1 hal) hra4 stu
    have hend := run_last run
    rcases hcase with hret | ⟨raw, op, L, f, d, hL, hm⟩
    · obtain ⟨c, hc, hce⟩ := List.mem_map.mp
        (raInv_reached hcfi hscan he' hreg hcalls h0 h0r hcall hsp reachu hu.2 hu.1)
      rw [hret, ← hce, hsp', ksp]
      exact winLe_sound (List.all_eq_true.mp hwin c hc) hx
    · exfalso
      have hc := hclosed _ hu.1 hal
      simp only [succsIn, f, d, hL, List.all_eq_true, decide_eq_true_eq] at hc
      exact hend ⟨hc _ hm, hex.trans hu.2⟩
  · cases run with
    | done _ => rw [hpc]; exact hx
    | step h _ _ => exact absurd h hin

end

end NoCompiler.Deployment.RV64
