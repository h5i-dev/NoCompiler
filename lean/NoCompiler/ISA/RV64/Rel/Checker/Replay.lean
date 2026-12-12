import NoCompiler.Rel.Checker.Gen.Replay
import NoCompiler.ISA.RV64.Rel.Composition.Refinement
open NoCompiler.ISA.RV64

/-! RV64 replay of a certified segment prefix (the definitions; the soundness theorems are in
`Composition/Segment/Replay.lean`). Kept apart so that a kernel check of a replay imports only
the checker, not the segment VCs. -/

namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel

/-- An RV64 replay node is bound to the exact 32-bit encoding fetched by the
    machine, including bits irrelevant to its symbolic effect. -/
def replayStamp (c : Code) (pc : Word) : Option Word :=
  (c.fetch pc).map (·.zeroExtend 64)

def replaySegmentWith (c : Code) (D : Dom) (cuts : List (Word × Nat))
    (dec : Path → Tm → Option Bool) (loads : Path → LdOp → Tm → Tm → Tm)
    (fuel : Nat) (pc : Word) (seed : Path) (tree : Gen.Replay) : Gen.ReplayOut :=
  Gen.replay NoCompiler.ISA.RV64.Rel.Lowered.isa { segmentCfg c D cuts with dec := dec, ldf := loads }
    replayStamp fuel [] (entrySide pc) seed tree

def replaySegment (c : Code) (D : Dom) (cuts : List (Word × Nat))
    (fuel : Nat) (pc : Word) (seed : Path) (tree : Gen.Replay) : Gen.ReplayOut :=
  replaySegmentWith c D cuts Path.lookup (segmentCfg c D cuts).ldf fuel pc seed tree

end NoCompiler.ISA.RV64.Rel
