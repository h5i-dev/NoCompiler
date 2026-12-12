import PersonScan.DisjointNestRule
import NoCompiler.Rel.Reorder.VisitP
open NoCompiler.ISA.RV64

/-! `disjoint_nest_of_visits` with a predicate `P` carried next to each side's cut
invariant. Neither cut pins `ra`, but every replayed visit needs it aligned, so
`P u := aligned (u.reg 1) 4` is the intended use. The conclusion also returns the
segment-chain properties of `reorder_sound`. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast
open Person.Conv.FinalImage (cLc cRcF)
open Person.ConvHot (Drc)

private abbrev M := PairCellReorder.mach
private abbrev L := DisjointLeftVisit.spec
private abbrev R := rightNestSpec
private abbrev C := PairCellReorder.originalCert

/-- `Visits` for the side whose invariant is strengthened by `P`. -/
def VisitsP (S : Spec) (code : Code) (w : Nat → Word) (N : Nat)
    (model : State → State → Prop) (P : State → Prop) : Prop :=
  ∀ k u n sf, S.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa w N k u → P u → k < N →
    Core.Run.N (M.step code) (M.inD Drc) n u sf →
    ∃ u' m, m < n ∧ Core.Run.N (M.step code) (M.inD Drc) m u' sf ∧
      Core.Steps (M.step code) (M.inD Drc) u u' ∧
      (S.toSideAt M NoCompiler.ISA.RV64.Rel.Lowered.isa code Drc w N model).Seg k u u' ∧
      (k + 1 < N → S.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa w N (k + 1) u' ∧ P u') ∧
      (k + 1 = N → S.Exit M NoCompiler.ISA.RV64.Rel.Lowered.isa w u')

/-- The side as seen by the reorder rule. -/
abbrev sideP (S : Spec) (code : Code) (w : Nat → Word) (N : Nat)
    (model : State → State → Prop) (P : State → Prop) : Reorder.Side State Byte :=
  S.toSideAtP (M := M) (I := NoCompiler.ISA.RV64.Rel.Lowered.isa) code Drc w N model P

theorem disjoint_nest_of_visitsP {w : Nat → Word} {NL NR : Nat}
    {leftModel rightModel : State → State → Prop} {PL PR : State → Prop}
    {l r finishL finishR : State}
    (nL : 0 < NL) (nR : 0 < NR)
    (startL : L.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa w NL 0 l) (pL : PL l)
    (startR : R.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa w NR 0 r) (pR : PR r)
    (visitsL : VisitsP L cLc w NL leftModel PL)
    (visitsR : VisitsP R cRcF w NR rightModel PR)
    (runL : Core.Run (M.step cLc) (M.inD Drc) l finishL)
    (runR : Core.Run (M.step cRcF) (M.inD Drc) r finishR)
    (agree : ∀ x, ¬ L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w x → l.mem x = r.mem x)
    (cell : let a := sideP L cLc w NL leftModel PL
            let b := sideP R cRcF w NR rightModel PR
      ∀ i j u u' v v' x, a.Inv i u → b.Inv j v → a.Seg i u u' → b.Seg j v v' →
        x ∈ a.addrs u → x ∈ b.addrs v →
        (∀ y, ¬ (y - C.out.W (env0 w)).toNat < (C.len.W (env0 w)).toNat →
          ¬ L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w y → u.mem y = v.mem y) →
        u.mem x = v.mem x → u'.mem x = v'.mem x) :
    ∃ u v, L.Exit M NoCompiler.ISA.RV64.Rel.Lowered.isa w u ∧ R.Exit M NoCompiler.ISA.RV64.Rel.Lowered.isa w v ∧
      Core.Steps (M.step cLc) (M.inD Drc) l u ∧ Core.Steps (M.step cRcF) (M.inD Drc) r v ∧
      (∀ x, ¬ L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w x → u.mem x = v.mem x) ∧
      Core.Run (M.step cLc) (M.inD Drc) u finishL ∧ Core.Run (M.step cRcF) (M.inD Drc) v finishR ∧
      (∀ F : State → State → Prop, (∀ a, F a a) → (∀ a b c, F a b → F b c → F a c) →
        (∀ k u u', (sideP L cLc w NL leftModel PL).Inv k u →
          (sideP L cLc w NL leftModel PL).Seg k u u' → F u u') → F l u) ∧
      (∀ F : State → State → Prop, (∀ a, F a a) → (∀ a b c, F a b → F b c → F a c) →
        (∀ k u u', (sideP R cRcF w NR rightModel PR).Inv k u →
          (sideP R cRcF w NR rightModel PR).Seg k u u' → F u u') → F r v) := by
  have okL := spec_ok_atP (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) DisjointLeftVisit.dec_sound
    (by decide +kernel) DisjointLeftVisit.visit_checked w NL startL visitsL
  have okR := spec_ok_atP (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) DisjointVisit.dec_sound
    (by decide +kernel) right_nest_visit w NR startR visitsR
  have zone : R.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w = L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w := rfl
  rw [zone] at okR
  obtain ⟨_, countedL⟩ := runL.toN
  obtain ⟨_, countedR⟩ := runR.toN
  obtain ⟨u, v, exitL, exitR, tookL, tookR, same, ⟨_, _, tailL⟩, ⟨_, _, tailR⟩, chainL, chainR⟩ :=
    reorder_sound _ _ okL okR nL nR ⟨startL, pL⟩ ⟨startR, pR⟩ countedL countedR agree cell
  exact ⟨u, v, exitL, exitR, tookL, tookR, same, Core.Run.ofN tailL, Core.Run.ofN tailR,
    chainL, chainR⟩

end Person.Program.Linux
