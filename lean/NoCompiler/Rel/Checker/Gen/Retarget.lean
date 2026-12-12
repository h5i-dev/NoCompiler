import NoCompiler.Rel.Checker.Gen.Sound

/-!
# Retargeting a call contract

A callee proved once under a contract `C` with no precondition can be used under a contract `C'`
whose results are other functions where a precondition `Pre'` holds: `C'` keeps `C`'s registers
(`hnone`) and maps each result register to a function equal to `C`'s there (`hout`). This is how two
equivalent callees share one contract: each is proved under its own functions, and the proof of
their equivalence (a region equivalence, say) gives the equalities, so the callers' checks see the
same uninterpreted function at both sides.
-/
namespace NoCompiler.Rel.Gen

variable {Img DomT : Type} {M : Mach Img DomT}

/-- Use a callee contract inside a larger region whose code agrees on callee steps. -/
theorem CallC.sem_extend {ra : Nat} {c c' : Img} {D D' : DomT} {C : CallC}
    (localContract : CallC.Sem M ra c D C)
    (domain : ∀ s, M.inD D s → M.inD D' s)
    (steps : ∀ s t, M.inD D s → (M.step c s t ↔ M.step c' s t)) :
    CallC.Sem M ra c' D' C := by
  have split : ∀ {n s f}, RunN (M := M) c' D' n s f →
      ∃ u j k, n = j + k ∧ RunN (M := M) c D j s u ∧ RunN (M := M) c' D' k u f := by
    intro n s f run
    induction run with
    | done outside =>
      exact ⟨_, 0, 0, rfl, .done (fun inside => outside (domain _ inside)), .done outside⟩
    | @step n s t f within step rest ih =>
      by_cases inner : M.inD D s
      · obtain ⟨u, j, k, size, prefixRun, suffixRun⟩ := ih
        exact ⟨u, j + 1, k, by omega, .step inner ((steps _ _ inner).mpr step) prefixRun, suffixRun⟩
      · exact ⟨s, 0, n + 1, by omega, .done inner, .step within step rest⟩
  have append : ∀ {m k s t f}, RunN (M := M) c D m s t → RunN (M := M) c' D' k t f →
      RunN (M := M) c' D' (m + k) s f := by
    intro m k s t f prefixRun suffixRun
    induction prefixRun with
    | done _ => simpa using suffixRun
    | step within step _ ih =>
      rw [Nat.succ_add]
      exact .step (domain _ within) ((steps _ _ within).mp step) (ih suffixRun)
  have lift : ∀ {s t}, Core.Steps (M.step c) (M.inD D) s t →
      Core.Steps (M.step c') (M.inD D') s t := by
    intro s t run
    induction run with
    | refl => exact .refl _
    | step within step _ ih => exact .step (domain _ within) ((steps _ _ within).mp step) ih
  obtain ⟨Pre, pre, ret, run⟩ := localContract
  refine ⟨Pre, pre, ret, ?_⟩
  intro s f n atEntry live retOk args fullRun
  obtain ⟨u, j, k, size, prefixRun, suffixRun⟩ := split fullRun
  obtain ⟨v, m, rest, shorter, localSteps, post⟩ := run s u j atEntry live retOk args prefixRun
  exact ⟨v, m + k, append rest suffixRun, by omega, lift localSteps, post⟩

theorem CallC.sem_retarget {ra : Nat} {c : Img} {D : DomT} {C C' : CallC}
    (h : CallC.Sem M ra c D C) (htriv : ∀ ρ a b x, (C.pre a b x).B ρ = true)
    (he : C'.e = C.e) (ha : C'.args = C.args) (hret : ∀ w, C'.retB w = true → C.retB w = true)
    (Pre' : Word → Word → Word → Prop)
    (hpre' : ∀ ρ a b x, (C'.pre a b x).B ρ = true → Pre' (a.W ρ) (b.W ρ) (x.W ρ))
    (hnone : ∀ r, r < 32 → C'.outs.lookup r = none → C.outs.lookup r = none)
    (hout : ∀ r k', r < 32 → C'.outs.lookup r = some k' → ∃ k, C.outs.lookup r = some k ∧
      ∀ a b x, Pre' a b x → M.uf k a b x = M.uf k' a b x) :
    CallC.Sem M ra c D C' := by
  obtain ⟨Pre, hPre, hretOk, hrun⟩ := h
  refine ⟨Pre', hpre', fun w hw => hretOk w (hret w hw), ?_⟩
  intro s sf n hpc hlive hra hP hr
  have hP0 : Pre (M.reg s C.args.1) (M.reg s C.args.2.1) (M.reg s C.args.2.2) :=
    hPre ⟨fun i => if i = 0 then M.reg s C.args.1 else if i = 1 then M.reg s C.args.2.1
        else M.reg s C.args.2.2, fun _ _ => 0, fun _ _ => 0, M.uf⟩
      (.var 0) (.var 1) (.var 2) (htriv _ _ _ _)
  rw [ha] at hP
  obtain ⟨u, m, hu, hm, hst, hpcu, hlu, hreg, hfl, hmem, hx⟩ :=
    hrun s sf n (he ▸ hpc) hlive hra hP0 hr
  refine ⟨u, m, hu, hm, hst, hpcu, hlu, fun r hr32 => ?_, hfl, hmem, hx⟩
  rw [hreg r hr32, ha]
  cases hk' : C'.outs.lookup r with
  | none => rw [hnone r hr32 hk']
  | some k' =>
    obtain ⟨k, hk, heq⟩ := hout r k' hr32 hk'
    rw [hk]
    exact heq _ _ _ hP

end NoCompiler.Rel.Gen
