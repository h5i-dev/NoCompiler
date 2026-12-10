import NoCompiler.Rel.Checker.Soundness

namespace NoCompiler.Rel

/-- Explore from a concrete cutpoint, using its registers and memory as the symbolic inputs. -/
def segmentCfg (c : Code) (D : Dom) (cuts : List (Word × Nat)) : Gen.Cfg Code Dom where
  c := c
  D := D
  inDom := Lowered.isa.inDom
  cuts := cuts
  dec := Path.lookup

def exploreSegment (c : Code) (D : Dom) (cuts : List (Word × Nat)) (fuel : Nat)
    (pc : Word) : Option (List (Side × Path)) :=
  Gen.explore Lowered.isa (segmentCfg c D cuts) fuel [] (entrySide pc) []

/-- Consume a nonempty segment of a concrete run. A Lean postcondition can inspect the
    represented entry and exit of each feasible explored path. The suffix ends at the same
    concrete state and has strictly fewer steps. -/
theorem segment_refine {c : Code} {D : Dom} {cuts : List (Word × Nat)} {fuel : Nat}
    {pc : Word} {outs : List (Side × Path)}
    (checked : exploreSegment c D cuts fuel pc = some outs)
    {s sf : State} {n : Nat} {Post : State → Prop}
    (atPC : s.pc = pc) (live : s.exit = none) (alignedRA : aligned (s.reg 1) 4)
    (run : Gen.RunN (M := traceMach s.trace) c D n s sf)
    (provePath : ∀ o ∈ outs, o.2.Holds (entryEnv s) → ∀ u,
      (entrySide pc).Rep (entryEnv s) s.trace s → o.1.Rep (entryEnv s) s.trace u → Post u) :
    ∃ u m, Post u ∧ Steps c D s u ∧ m < n ∧
      Gen.RunN (M := traceMach u.trace) c D m u sf := by
  have entry := entrySide_rep s pc atPC live
  have rep : Gen.Rep (traceMach s.trace) Lowered.isa.ra (entryEnv s) (entrySide pc) s :=
    ⟨atPC, live, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, trivial, rfl⟩
  have loads : LdSound (segmentCfg c D cuts).ldf := fun ρ _ op mem addr _ =>
    nf_eval ρ (.ld op mem addr)
  obtain ⟨o, ho, path, u, m, repr, rest, progress, pathToEnd⟩ :=
    Gen.explore_sound (traceSym s.trace) (segmentCfg c D cuts) rfl lookup_sound loads
      (show aligned ((entryEnv s).w 1) 4 from alignedRA) rfl
      _ _ _ _ _ checked s n rep (by simp [Path.Holds]) rfl run
  have exitRep := sideRep_of_rep repr
  exact ⟨u, m, provePath o ho path u entry exitRep, steps_of_gen pathToEnd, progress, exitRep.2.2.1 ▸ rest⟩

end NoCompiler.Rel

namespace NoCompiler.Exec

/-- Strengthen a checked execution by a property of the final state of each concrete run. -/
theorem refine_of_run {c : Code} {P : Perm} {D : Dom} {Q Post : State → Prop} {s : State}
    (checked : Exec c P D Q s) (post : ∀ t, Rel.Run c D s t → Post t) :
    Exec c P D (fun t => Q t ∧ Post t) s := by
  unfold Exec at checked ⊢
  induction checked with
  | done h => exact .done ⟨h.1, h.2, post _ (.done h.1)⟩
  | step inside existsStep _ ih =>
    exact .step inside existsStep fun u step =>
      ih u step (fun t tail => post t (.step inside (step.mono (Shared.Perm.le_top _)) tail))

end NoCompiler.Exec
