import NoCompiler.Rel.Composition.Refinement

namespace NoCompiler.Rel

/-- A byte set represented by a union of machine regions. Used for both reads
    of a Lean predicate and upper bounds on writes. -/
abbrev Footprint := List Region

namespace Footprint

def mem (regions : Footprint) (x : Word) : Prop := ∃ r ∈ regions, r.mem x

def Sub (small large : Footprint) : Prop := ∀ x, mem small x → mem large x

def Disjoint (reads writes : Footprint) : Prop := ∀ x, mem reads x → ¬ mem writes x

end Footprint

/-- Agreement outside an upper bound on writes. The bound need not equal the
    set of bytes whose values changed. -/
def WriteFrame (writes : Footprint) (s u : State) : Prop :=
  ∀ x, ¬ Footprint.mem writes x → u.mem x = s.mem x

/-- A Lean memory predicate that only depends on its declared read regions. -/
def ReadsOnly (reads : Footprint) (P : (Word → Byte) → Prop) : Prop :=
  ∀ ⦃m m'⦄, (∀ x, Footprint.mem reads x → m' x = m x) → P m → P m'

theorem WriteFrame.transport {reads writes : Footprint} {s u : State}
    {P : (Word → Byte) → Prop} (frame : WriteFrame writes s u)
    (locality : ReadsOnly reads P) (disjoint : Footprint.Disjoint reads writes)
    (initial : P s.mem) : P u.mem :=
  locality (fun x hx => frame x (disjoint x hx)) initial

/-- The whole write range of a decoded ordinary instruction, evaluated at
    its concrete source. An undecoded instruction, fault opcode, or environment
    step has no summary here. A jump accounts only for the jump itself. -/
def instructionWrites (c : Code) (s : State) : Option Footprint :=
  match c.instr s.pc with
  | some (.store op rs _ off) => some [⟨ea s rs off, op.width⟩]
  | some .ecall | some .unimp | none => none
  | some _ => some []

theorem Step.frame_of_instructionWrites {c : Code} {P : Perm} {s u : State}
    {writes : Footprint} (step : Step c P s u)
    (computed : instructionWrites c s = some writes) : WriteFrame writes s u := by
  intro x outside
  cases step with
  | exec _ hi _ hex =>
    rcases exec_frame hex with same | ⟨op, rs, src, off, rfl, stored⟩
    · exact congrFun same x
    · have eq : [⟨ea s rs off, op.width⟩] = writes := by
        simpa [instructionWrites, hi] using computed
      rw [stored]
      apply writeLE_other
      exact Nat.le_of_not_lt fun hit =>
        outside (eq ▸ ⟨⟨ea s rs off, op.width⟩, List.mem_singleton_self _, hit⟩)
  | sys _ hi _ _ => simp [instructionWrites, hi] at computed

/-- Coverage obligation for a segment. Every reachable concrete transition
    must have a supported instruction footprint contained in the declared
    regions. This counts stores even when later stores overwrite their bytes. -/
def SegmentWriteCover (c : Code) (D : Dom) (s : State) (writes : Footprint) : Prop :=
  ∀ u, Steps c D s u → D.mem u.pc → ∀ v, Step c Perm.top u v →
    ∃ actual, instructionWrites c u = some actual ∧ Footprint.Sub actual writes

theorem Steps.write_frame {c : Code} {D : Dom} {s u : State} {writes : Footprint}
    (path : Steps c D s u) (cover : SegmentWriteCover c D s writes) : WriteFrame writes s u := by
  induction path with
  | refl => exact fun _ _ => rfl
  | @step s v u inside next _ ih =>
    obtain ⟨actual, computed, sub⟩ := cover s (.refl s) inside v next
    have tail := ih (fun t path ht w step => cover t (.step inside next path) ht w step)
    exact fun x hx => (tail x hx).trans
      (Step.frame_of_instructionWrites next computed x (fun h => hx (sub x h)))

/-- The ordinary symbolic segment rule with a frame for its concrete prefix.
    Coverage concerns actual instructions, independently of the endpoint
    memory representation or the normalizer's treatment of overwritten stores. -/
theorem segment_refine_frame {c : Code} {D : Dom} {cuts : List (Word × Nat)} {fuel : Nat}
    {pc : Word} {outs : List (Side × Path)} {s sf : State} {n : Nat}
    {Post : State → Prop} {writes : Footprint}
    (checked : exploreSegment c D cuts fuel pc = some outs)
    (atPC : s.pc = pc) (live : s.exit = none) (alignedRA : aligned (s.reg 1) 4)
    (run : Gen.RunN (M := traceMach s.trace) c D n s sf)
    (cover : SegmentWriteCover c D s writes)
    (provePath : ∀ o ∈ outs, o.2.Holds (entryEnv s) → ∀ u,
      (entrySide pc).Rep (entryEnv s) s.trace s → o.1.Rep (entryEnv s) s.trace u → Post u) :
    ∃ u m, (Post u ∧ WriteFrame writes s u) ∧ Steps c D s u ∧ m < n ∧
      Gen.RunN (M := traceMach u.trace) c D m u sf := by
  obtain ⟨u, m, post, path, progress, rest⟩ :=
    segment_refine checked atPC live alignedRA run provePath
  exact ⟨u, m, ⟨post, Steps.write_frame path cover⟩, path, progress, rest⟩

/-- A one-instruction segment of a concrete run. Using the instruction's
    exact footprint avoids imposing coverage obligations on the later suffix. -/
theorem step_segment_frame {c : Code} {D : Dom} {s sf : State} {n : Nat} {writes : Footprint}
    (inside : (traceMach s.trace).inD D s)
    (computed : instructionWrites c s = some writes)
    (run : Gen.RunN (M := traceMach s.trace) c D n s sf) :
    ∃ u m, Step c Perm.top s u ∧ WriteFrame writes s u ∧ m < n ∧
      Gen.RunN (M := traceMach u.trace) c D m u sf := by
  cases run with
  | done hf => exact (hf inside).elim
  | @step m s u sf _ step rest =>
    exact ⟨u, m, step, Step.frame_of_instructionWrites step computed, Nat.lt_succ_self _, rest⟩

end NoCompiler.Rel

namespace NoCompiler

open Rel

/-- A summarized call uses the complete callee write permission, including
    its stack region. A smaller claimed footprint requires a checked proof
    that the entire permission is included. -/
theorem VerifiedImg.call_with_write_frame {α : Type} {c : Code} {Dg D : Dom}
    {entry : Word} {sp : Spec α} {P : Perm} {Q : State → Prop} {s : State}
    {writes : Footprint} (verified : VerifiedImg c Dg entry sp) (a : α)
    (he : Entry Dg entry s) (pre : sp.pre a s) (sub : Dg.sub D) (perm : (sp.perm a s).le P)
    (cover : Footprint.Sub (sp.perm a s).wr writes)
    (next : ∀ u, sp.Done a s u → WriteFrame writes s u → Reach c P D Q u) :
    Reach c P D Q s :=
  verified.call a he pre sub perm fun u done frame =>
    next u done (fun x hx => frame x (fun h => hx (cover x h)))

end NoCompiler
