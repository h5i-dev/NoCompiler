import ReplayPlans
import Examples.PackCorrect
open NoCompiler.ISA.RV64.Rel

namespace PackWorkflow
open NoCompiler NoCompiler.ISA.RV64 NoCompiler.Rel NoCompiler.Typed Examples.PackCorrect

structure Params where
  tokens : TokEnv
  args : Val × TokFp
  start : State
  pc : start.pc = 0x201c
  live : start.exit = none
  ra : aligned (start.reg 1) 4
  setup : ∀ t, t.pc = fn.entry → t.exit = none → t.reg 1 = 0x2020 →
    t.reg 2 = start.reg 2 → (sig.spec tokens).pre args t
  sp : aligned (start.reg 2) 16
  zero : start.reg 10 = 0

def contract : NoCompiler.ISA.RV64.Rel.Composition.ReplayWorkflow.Contract PackEntry.plan PackContinuation.plan where
  full := replayCaller
  domain := replayCallerDom
  Inputs := Params
  start := Params.start
  post _ u := (u.pc = 0x2028 ∧ ∃ t, Packed t u ∧ WriteFrame (packWrites t) t u) ∨ u.exit ≠ none
  pipeline p := replay_pack_pipeline true p.tokens p.args p.start p.pc p.live p.ra p.setup p.sp p.zero

end PackWorkflow
