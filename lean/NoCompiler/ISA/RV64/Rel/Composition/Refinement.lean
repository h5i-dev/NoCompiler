import NoCompiler.ISA.RV64.Rel.Checker.Soundness
open NoCompiler.ISA.RV64

namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel

/-- Explore from a concrete cutpoint, using its registers and memory as the symbolic inputs. -/
def segmentCfg (c : Code) (D : Dom) (cuts : List (Word × Nat)) : Gen.Cfg Code Dom where
  c := c
  D := D
  inDom := NoCompiler.ISA.RV64.Rel.Lowered.isa.inDom
  cuts := cuts
  dec := Path.lookup

def exploreSegment (c : Code) (D : Dom) (cuts : List (Word × Nat)) (fuel : Nat)
    (pc : Word) : Option (List (Side × Path)) :=
  Gen.explore NoCompiler.ISA.RV64.Rel.Lowered.isa (segmentCfg c D cuts) fuel [] (entrySide pc) []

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
  have rep : Gen.Rep (traceMach s.trace) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (entryEnv s) (entrySide pc) s :=
    ⟨atPC, live, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, trivial, rfl⟩
  have loads : LdSound (segmentCfg c D cuts).ldf := fun ρ _ op mem addr _ =>
    nf_eval ρ (.ld op mem addr)
  obtain ⟨o, ho, path, u, m, repr, rest, progress, pathToEnd⟩ :=
    Gen.explore_sound (traceSym s.trace) (segmentCfg c D cuts) rfl lookup_sound loads (Gen.callsOk_nil rfl)
      (show aligned ((entryEnv s).w 1) 4 from alignedRA) rfl
      _ _ _ _ _ checked s n rep (by simp [Path.Holds]) rfl run
  have exitRep := sideRep_of_rep repr
  exact ⟨u, m, provePath o ho path u entry exitRep, steps_of_gen pathToEnd, progress, exitRep.2.2.1 ▸ rest⟩

/-- A projection of an explored path onto the registers used by the Lean proof. -/
structure SegmentObservation where
  pc : Option Word
  regs : List (Reg × Tm)
  mem : Tm
  path : Path
  deriving DecidableEq

def SegmentObservation.project (regs : List Reg) (o : Side × Path) : SegmentObservation :=
  ⟨o.1.pc, regs.map (fun r => (r, o.1.get r)), o.1.mem, o.2⟩

/-- Concrete facts obtained by interpreting a projection in the segment's entry state. -/
structure SegmentObservation.Holds (o : SegmentObservation) (s u : State) : Prop where
  pc : match o.pc with | some pc => u.pc = pc | none => u.pc = s.reg 1
  live : u.exit = none
  trace : u.trace = s.trace
  reg : ∀ r t, (r, t) ∈ o.regs → u.reg r = t.W (entryEnv s)
  mem : u.mem = o.mem.M (entryEnv s)
  path : o.path.Holds (entryEnv s)

theorem SegmentObservation.of_rep {s u : State} {o : Side × Path} {regs : List Reg}
    (cond : o.2.Holds (entryEnv s)) (rep : o.1.Rep (entryEnv s) s.trace u) :
    (project regs o).Holds s u := by
  obtain ⟨pc, live, trace, vals, mem⟩ := rep
  refine ⟨pc, live, trace, ?_, mem, cond⟩
  intro r t h
  obtain ⟨q, _, eq⟩ := List.mem_map.mp h
  cases eq
  exact vals r

/-- Prove a segment postcondition by computing just the path data it needs. -/
theorem segment_paths {outs : List (Side × Path)} {regs : List Reg}
    {expected : List SegmentObservation} {s : State} {Post : State → Prop}
    (checked : outs.map (SegmentObservation.project regs) = expected)
    (prove : ∀ o ∈ expected, ∀ u, o.Holds s u → Post u)
    (o : Side × Path) (ho : o ∈ outs) (cond : o.2.Holds (entryEnv s))
    (u : State) (rep : o.1.Rep (entryEnv s) s.trace u) : Post u :=
  prove _ (checked ▸ List.mem_map_of_mem ho) u (SegmentObservation.of_rep cond rep)

/-- The explored paths when success is checked separately, without equality on symbolic states. -/
theorem exploreSegment_eq_some {c : Code} {D : Dom} {cuts : List (Word × Nat)} {fuel : Nat}
    {pc : Word} (ok : (exploreSegment c D cuts fuel pc).isSome) :
    exploreSegment c D cuts fuel pc = some ((exploreSegment c D cuts fuel pc).getD []) := by
  cases h : exploreSegment c D cuts fuel pc with
  | none => simp [h] at ok
  | some => rfl

end NoCompiler.ISA.RV64.Rel

namespace NoCompiler.ISA.RV64.Exec

/-- Strengthen a checked execution by a property of the final state of each concrete run. -/
theorem refine_of_run {c : Code} {P : Perm} {D : Dom} {Q Post : State → Prop} {s : State}
    (checked : Exec c P D Q s) (post : ∀ t, NoCompiler.ISA.RV64.Rel.Run c D s t → Post t) :
    Exec c P D (fun t => Q t ∧ Post t) s := by
  unfold Exec at checked ⊢
  induction checked with
  | done h => exact .done ⟨h.1, h.2, post _ (.done h.1)⟩
  | step inside existsStep _ ih =>
    exact .step inside existsStep fun u step =>
      ih u step (fun t tail => post t (.step inside (step.mono (Machine.Perm.le_top _)) tail))

end NoCompiler.ISA.RV64.Exec

namespace NoCompiler.ISA.RV64

/-- Add a Lean predicate to normal returns while retaining the callee's exit
    contract and permissions. The result can be passed directly to `VerifiedImg.call`. -/
def Spec.refineReturn {α : Type} (sp : Spec α) (Post : α → State → State → Prop) : Spec α :=
  { sp with post := fun a s u => sp.post a s u ∧ Post a s u }

theorem VerifiedImg.refine_return {α : Type} {c : Code} {D : Dom} {entry : Word}
    {sp : Spec α} {Post : α → State → State → Prop}
    (h : ∀ a s, Entry D entry s → sp.pre a s →
      Exec c (sp.perm a s) D (fun u => sp.Done a s u ∧ (u.exit = none → Post a s u)) s) :
    VerifiedImg c D entry (sp.refineReturn Post) := by
  intro a s he pre
  exact (h a s he pre).mono fun u ⟨done, post⟩ => by
    rcases done with ⟨live, pc, preserved, old⟩ | exit
    · exact Or.inl ⟨live, pc, preserved, old, post live⟩
    · exact Or.inr exit

end NoCompiler.ISA.RV64
