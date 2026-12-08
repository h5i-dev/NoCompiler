import Person.LevelDec

/-!
# L's side summary (person-orig ConvPerChannel's loop nest)

`RC.left` is L's nest as one level (visits ranked by the out index, one byte each). From its check
(`hck`), its visit check (`hv`) and the closed form of each out byte over the start memory
(`hval`), every finished run from the head at rank 0 passes the exit, leaves memory alone outside
the out region and L's write zone, and writes out byte `x` as `FL w0 m0 x` (W's `SideSum`, with
the start memory `m0` an argument of the closed form).
-/
namespace Person.ConvSumL
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

abbrev M := Lowered.mach

theorem sumL (hck : RC.left.check I decV cL DL = true)
    (hv : RC.left.visitOk I decV RC.out RC.len RC.lim = true)
    (FL : (Nat → Word) → (Word → NoCompiler.Byte) → Word → NoCompiler.Byte)
    (hN : ∀ w0 N u0, RC.left.Inv M I w0 N 0 u0 → 0 < N)
    (hval : ∀ w0 N u0 k u u', RC.left.Inv M I w0 N 0 u0 → RC.left.Inv M I w0 N k u →
      (RC.left.toSide M I decV cL DL w0 N).Seg k u u' →
      (∀ y, ¬ (y - RC.out.W (env0 w0)).toNat < (RC.len.W (env0 w0)).toNat →
        ¬ RC.left.WZ I w0 y → M.mem u y = M.mem u0 y) →
      ∀ x ∈ RC.left.addrs M u, M.mem u' x = FL w0 (M.mem u0) x) :
    ∀ w0 N u0 sf, RC.left.Inv M I w0 N 0 u0 → Core.Run (M.step cL) (M.inD DL) u0 sf →
      ∃ uE, Core.Steps (M.step cL) (M.inD DL) u0 uE ∧ Core.Run (M.step cL) (M.inD DL) uE sf ∧
        RC.left.Exit M I w0 uE ∧
        (∀ x, ¬ (x - RC.out.W (env0 w0)).toNat < (RC.len.W (env0 w0)).toNat →
          ¬ RC.left.WZ I w0 x → M.mem uE x = M.mem u0 x) ∧
        ∀ x, (x - RC.out.W (env0 w0)).toNat < (RC.len.W (env0 w0)).toNat →
          M.mem uE x = FL w0 (M.mem u0) x := by
  intro w0 N u0 sf h0 hrun
  obtain ⟨n, hn⟩ := hrun.toN
  obtain ⟨uE, hE, hst, ⟨m, _, hm⟩, hfr, hout⟩ :=
    spec_level (hI := Lowered.sym) decV_sound hck hv w0 (hN w0 N u0 h0) h0 (FL w0 (M.mem u0))
      (fun k u u' hk hs hag => hval w0 N u0 k u u' h0 hk hs hag) hn
  exact ⟨uE, hst, Core.Run.ofN hm, hE, hfr, hout⟩

end Person.ConvSumL
