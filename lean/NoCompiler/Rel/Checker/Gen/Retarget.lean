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
