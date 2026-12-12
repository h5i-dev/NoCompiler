import NoCompiler.Deployment.Linux.Readlink
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux.GetRandom
open NoCompiler.Rel

/-- Nonblocking urandom reads within the full-return size bound. -/
def Request (s : State) : Prop :=
  s.reg 17 = 278 ∧ s.reg 12 = 1 ∧ (s.reg 11).toNat ≤ 256

/-- Readiness is supplied by the environment. When initialized, the
environment may supply any byte sequence of the requested length. -/
inductive Call {OS : Type} (initialized : Bool) (permissions : OS → Perm)
    (os : OS) (s : State) : Outcome OS → Prop where
  | ready (request : Request s) (isReady : initialized = true) (bytes : List Byte)
      (length : bytes.length = (s.reg 11).toNat)
      (writable : (permissions os).canWrite (s.reg 10) bytes.length) :
      Call initialized permissions os s (.returned os (NoCompiler.Deployment.Linux.Readlink.output (s.reg 10) bytes) [])
  | notReady (request : Request s) (isReady : initialized = false) :
      Call initialized permissions os s (.returned os ⟨-(11 : Word), [], [], [], []⟩ [])

theorem match_call {OS : Type} {initialized : Bool} {permissions : OS → Perm}
    {l r : OS} {s t : State} {out : Outcome OS}
    (reply : Call initialized permissions l s out)
    (right : Request t) (count : s.reg 11 = t.reg 11)
    (writable : (permissions r).canWrite (t.reg 10) (t.reg 11).toNat) :
    ∃ other, Call initialized permissions r t other ∧ NoCompiler.Deployment.Linux.Readlink.Matched out other := by
  cases reply with
  | ready _ yes bytes length _ =>
    refine ⟨_, .ready right yes bytes (length.trans (congrArg BitVec.toNat count)) ?_,
      .copied l r (s.reg 10) (t.reg 10) bytes⟩
    rw [length, count]
    exact writable
  | notReady _ no =>
    exact ⟨_, .notReady right no, .error l r _⟩

#print axioms match_call

end NoCompiler.Deployment.Linux.GetRandom
