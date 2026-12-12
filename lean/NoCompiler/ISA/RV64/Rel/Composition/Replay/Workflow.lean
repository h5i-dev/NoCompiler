import NoCompiler.ISA.RV64.Rel.Composition.Replay.Elf
import NoCompiler.ISA.RV64.Rel.Composition.Replay.Summary
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

namespace NoCompiler.ISA.RV64.Rel.Composition.ReplayWorkflow
open NoCompiler.Rel

/-- The exact configuration selected by a replay producer. Unlike a
    contract, this is just the existing symbolic replay input. -/
structure Plan where
  code : Code
  domain : Dom
  cuts : List (Word × Nat)
  fuel : Nat
  entry : Word
  seed : Path
  tree : Gen.Replay
  decision : Path → Tm → Option Bool
  loads : Path → LdOp → Tm → Tm → Tm

def Plan.replayIn (p : Plan) (D : Dom) : Gen.ReplayOut :=
  replaySliceWith p.code D p.cuts p.decision p.loads p.fuel p.entry p.seed p.tree

def Plan.CertifiedAt (p : Plan) (size : Nat) (read : Nat → Option UInt8) : Prop :=
  replayElfBound size read p.code = true ∧ DecSound p.decision ∧ LdSound p.loads ∧
    (replaySegmentWith p.code p.domain p.cuts p.decision p.loads p.fuel p.entry p.seed p.tree).isSome = true

/-- The caller's obligations for using a particular plan on a containing run.
    The seed and path VCs are discharged in the concrete entry environment. -/
def Plan.Use (p : Plan) (full : Code) (D : Dom) (s : State) (Post : State → Prop) : Prop :=
  ∃ regs outs,
    (∀ pc w, p.code.fetch pc = some w → full.fetch pc = some w) ∧
    DecSound p.decision ∧ LdSound p.loads ∧ p.replayIn D = some outs ∧
    s.pc = p.entry ∧ s.exit = none ∧ aligned (s.reg 1) 4 ∧
    p.seed.Holds (entryEnv s) ∧ SegmentVC regs outs s Post

theorem Plan.Use.sound {p : Plan} {full : Code} {D : Dom} {s : State} {Post : State → Prop}
    (h : p.Use full D s Post) : ReplayPrefix full D s Post := by
  intro n sf run
  obtain ⟨regs, outs, agree, dec, loads, checked, pc, live, ra, seed, vc⟩ := h
  exact consume_replaySliceWith agree dec loads regs checked pc live ra seed run vc

/-- A Lean bridge places an ordinary verified call or block theorem between
    the exact selected plans. The frame and early exit obligations remain
    explicit ordinary Lean predicates. -/
structure Pipeline (first last : Plan) (full : Code) (D : Dom) (s : State)
    (Post : State → Prop) where
  Cut : State → Prop
  Alternate : State → Prop
  Resume : State → State → Prop
  Early : State → State → Prop
  writes : State → State → NoCompiler.Machine.Footprint
  firstUse : first.Use full D s (fun t => Cut t ∨ Alternate t)
  summary : ∀ t, Cut t → ReplaySummary full D t
    (fun u => (Resume t u ∧ WriteFrame (writes t u) t u) ∨ Early t u)
  suffix : ∀ t u, Cut t → Resume t u → WriteFrame (writes t u) t u →
    last.Use full D u Post
  alternate : ∀ t, Alternate t → Post t
  early : ∀ t u, Cut t → Early t u → Post u

theorem Pipeline.sound {first last : Plan} {full : Code} {D : Dom} {s : State}
    {Post : State → Prop} (p : Pipeline first last full D s Post) : ReplayPrefix full D s Post :=
  fun run => replay_summary_replay p.firstUse.sound p.summary
    (fun t u cut resume frame => (p.suffix t u cut resume frame).sound) p.alternate p.early run

/-- The input type can carry arbitrary caller parameters and checked semantic
    premises. The CLI audits the theorem universally over these inputs. -/
structure Contract (first last : Plan) where
  full : Code
  domain : Dom
  Inputs : Type
  start : Inputs → State
  post : Inputs → State → Prop
  pipeline : ∀ i, Pipeline first last full domain (start i) (post i)

theorem Contract.sound {first last : Plan} (contract : Contract first last) (i : contract.Inputs) :
    ReplayPrefix contract.full contract.domain (contract.start i) (contract.post i) :=
  fun run => (contract.pipeline i).sound run

end NoCompiler.ISA.RV64.Rel.Composition.ReplayWorkflow
