import NoCompiler.Rel.Checker.Gen.Replay
import NoCompiler.ISA.RV64.Rel.Checker.Soundness
open NoCompiler.ISA.RV64.Rel

namespace NoCompiler.Rel

/-- An RV64 replay node is bound to the exact 32-bit encoding fetched by the
    machine, including bits irrelevant to its symbolic effect. -/
def replayStamp (c : Code) (pc : Word) : Option Word :=
  (c.fetch pc).map (·.zeroExtend 64)

private def replayCfg (c : Code) (D : Dom) (cuts : List (Word × Nat)) :
    Gen.Cfg Code Dom := { c, D, cuts, inDom := NoCompiler.ISA.RV64.Rel.Lowered.isa.inDom, dec := Path.lookup }

def replaySegmentWith (c : Code) (D : Dom) (cuts : List (Word × Nat))
    (dec : Path → Tm → Option Bool) (loads : Path → LdOp → Tm → Tm → Tm)
    (fuel : Nat) (pc : Word) (seed : Path) (tree : Gen.Replay) : Gen.ReplayOut :=
  Gen.replay NoCompiler.ISA.RV64.Rel.Lowered.isa { replayCfg c D cuts with dec := dec, ldf := loads }
    replayStamp fuel [] (entrySide pc) seed tree

def replaySegment (c : Code) (D : Dom) (cuts : List (Word × Nat))
    (fuel : Nat) (pc : Word) (seed : Path) (tree : Gen.Replay) : Gen.ReplayOut :=
  replaySegmentWith c D cuts Path.lookup (replayCfg c D cuts).ldf fuel pc seed tree


end NoCompiler.Rel
