import NoCompiler.Deployment.RV64.ControlFlow.Cfi
import NoCompiler.ISA.RV64.Rel.LoweredSound
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Replay of straight-line mixed-width RV64 blocks. The schedule locates
real instructions. The existing lowering and symbolic interpreter prove
their register and memory effects. -/
namespace NoCompiler.ISA.RV64.Rel.MixedBlock
open NoCompiler.Rel

open NoCompiler.Machine NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Lowering (view sem evs)
open NoCompiler.ISA.RV64.Lowering.Mixed (lowerInt outM lowerInt_run)

structure Row where
  pc : Word
  raw : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32
  deriving DecidableEq

def first (rows : List Row) (stop : Word) : Word :=
  (rows.head?.map Row.pc).getD stop

def checked (fetch : Word → Option (NoCompiler.ISA.RV64.Mixed.Width × BitVec 32)) (stop : Word) :
    List Row → Bool
  | [] => true
  | row :: rest =>
    (fetch row.pc == some row.raw) &&
    (match NoCompiler.ISA.RV64.Mixed.decodeFetched row.raw with
      | some (.integer i) =>
        i != .ecall && staticSuccs row.pc row.raw.1 (.integer i) == some [first rest stop]
      | _ => false) && checked fetch stop rest

def operations (rows : List Row) : List NoCompiler.ISA.RV64.Lowering.Op :=
  rows.flatMap fun row =>
    match NoCompiler.ISA.RV64.Mixed.decodeFetched row.raw with
    | some (.integer i) => lowerInt row.raw.1 i
    | _ => []

theorem execInteger_of_bound {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm}
    {a b : NoCompiler.ISA.RV64.Mixed.State} {raw : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32} {i : Instr}
    (fetched : img.fetch a.integer.pc = some raw)
    (decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some (.integer i))
    (one : NoCompiler.ISA.RV64.Mixed.Step img P a b) :
    NoCompiler.ISA.RV64.Mixed.execInteger raw.1 i a.integer = some b.integer := by
  cases one with
  | @exec op instruction read decode _ _ effect =>
    have rawEq := Option.some.inj (read.symm.trans fetched)
    subst op
    have opEq := Option.some.inj (decode.symm.trans decoded)
    subst instruction
    simp only [NoCompiler.ISA.RV64.Mixed.exec, Option.map_eq_some_iff] at effect
    obtain ⟨u, execution, eq⟩ := effect
    exact congrArg NoCompiler.ISA.RV64.Mixed.State.integer eq ▸ execution

private theorem widen_steps {σ : Type} {step : σ → σ → Prop} {P Q : σ → Prop}
    {s t : σ} (path : Core.Steps step P s t) (implies : ∀ u, P u → Q u) :
    Core.Steps step Q s t := by
  induction path with
  | refl => exact .refl _
  | step active advance _ ih => exact .step (implies _ active) advance ih

/-- Consume the scheduled ELF steps and obtain the micro-operation run
on the same concrete endpoints. -/
theorem lower_prefix {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {inside : NoCompiler.ISA.RV64.Mixed.State → Prop}
    {rows : List Row} {stop : Word} {a z : NoCompiler.ISA.RV64.Mixed.State} {n : Nat}
    (check : checked img.fetch stop rows = true) (entry : a.integer.pc = first rows stop)
    (covered : ∀ s, s.integer.pc ∈ rows.map Row.pc → inside s)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Mixed.Step img P) inside n a z) :
    ∃ b m es, b.integer.pc = stop ∧ m + rows.length = n ∧
      Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img P) (fun s => s.integer.pc ∈ rows.map Row.pc) a b ∧
      MOp.run sem (operations rows) (view a.integer) = (.ok (view b.integer), es) ∧
      Core.Run.N (NoCompiler.ISA.RV64.Mixed.Step img P) inside m b z := by
  induction rows generalizing a n with
  | nil => exact ⟨a, n, [], entry, rfl, .refl _, rfl, run⟩
  | cons row rest ih =>
    have entryPc : a.integer.pc = row.pc := entry
    have active : inside a := covered a (by rw [entryPc]; exact List.mem_cons_self ..)
    have firstStep :
        ∃ next k, n = k + 1 ∧ NoCompiler.ISA.RV64.Mixed.Step img P a next ∧ Core.Run.N (NoCompiler.ISA.RV64.Mixed.Step img P) inside k next z := by
      cases run with
      | done dead => exact False.elim (dead active)
      | step _ one tail => exact ⟨_, _, rfl, one, tail⟩
    obtain ⟨next, k, count, one, tail⟩ := firstStep
    simp only [checked, Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨⟨word, op⟩, restCheck⟩ := check
    split at op
    · rename_i i decoder
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at op
      obtain ⟨noSys, successor⟩ := op
      have fetched : img.fetch a.integer.pc = some row.raw := by rwa [entryPc]
      have whereNext : next.integer.pc = first rest stop := by
        apply List.mem_singleton.mp
        exact step_succ one fetched decoder (by rwa [entryPc])
      have exactRun := execInteger_of_bound fetched decoder one
      have lowering := lowerInt_run row.raw.1 i a.integer
      have outcome : outM row.raw.1 i a.integer = .ok (view next.integer) := by
        cases i <;> simp_all [outM]
      obtain ⟨b, m, es, hpc, countTail, taken, replay, suffix⟩ :=
        ih restCheck whereNext (fun s hs => covered s (.tail _ hs)) tail
      have widened : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img P)
          (fun s => s.integer.pc ∈ (row :: rest).map Row.pc) next b :=
        widen_steps taken (fun _ active => .tail _ active)
      refine ⟨b, m, evs i a.integer ++ es, hpc, by simp only [List.length_cons]; omega,
        .step (by rw [entryPc]; exact List.mem_cons_self ..) one widened, ?_, suffix⟩
      simp only [operations, List.flatMap_cons, decoder, MOp.run_append]
      rw [lowering, outcome]
      change seqR (.ok (view next.integer), evs i a.integer)
        (MOp.run sem (operations rest)) = (.ok (view b.integer), evs i a.integer ++ es)
      simp only [seqR, replay]
    · contradiction

theorem checked_congr {f g : Word → Option (NoCompiler.ISA.RV64.Mixed.Width × BitVec 32)}
    {stop : Word} {rows : List Row} (agree : ∀ r ∈ rows, f r.pc = g r.pc) :
    checked f stop rows = checked g stop rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [checked, agree row (List.mem_cons_self ..),
      ih (fun r hr => agree r (.tail _ hr))]

def symbolic (rows : List Row) (fuel : Nat) (entry : Side) : NoCompiler.Rel.Symbolic.MicroOp.Result Tm NoCompiler.ISA.RV64.Rel.Lowered.FlowState :=
  (NoCompiler.ISA.RV64.Rel.Lowered.flow (fun op m a => nf (.ld op m a))).run fuel false (operations rows) { side := entry }

/-- Reuse the normal RV64 symbolic interpretation at either instruction width. -/
theorem symbolic_sound {rows : List Row} {fuel : Nat} {σ : Side} {ρ : Env} {s t : State}
    {events : List (Ev 64)} (hrep : Gen.Rep NoCompiler.ISA.RV64.Rel.Lowered.mach 1 ρ σ s)
    (hret : aligned (ρ.w 1) 4) (lowered : MOp.run sem (operations rows) (view s) = (.ok (view t), events)) :
    (symbolic rows fuel σ).covers (fun cond => cond.B ρ) (fun q => NoCompiler.ISA.RV64.Rel.Lowered.Holds ρ q (view t)) :=
  NoCompiler.Rel.Symbolic.MicroOp.Symbolic.run_sound (NoCompiler.ISA.RV64.Rel.Lowered.flow_sound (fun op m a => nf_eval ρ (.ld op m a)))
    fuel false (NoCompiler.ISA.RV64.Rel.Lowered.holds_init hrep hret) lowered

/-- A straight block has a concrete successor PC. The symbolic runner's
internal return-address placeholder can be zero even when the real link is
only halfword aligned. Slot 63 retains the actual machine register x1. -/
def blockSide (entry : Word) : Side :=
  ⟨some entry, fun r => .var (if r = 1 then 63 else r), .mvar 0⟩

def blockEnv (s : State) : Env :=
  { Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s with w := fun r =>
      if r = 1 then 0 else if r = 63 then s.reg 1 else regN s r }

private theorem blockRep {s : State} {entry : Word}
    (pc : s.pc = entry) (live : s.exit = none) :
    Gen.Rep NoCompiler.ISA.RV64.Rel.Lowered.mach 1 (blockEnv s) (blockSide entry) s := by
  refine ⟨pc, live, ?_, ?_, rfl, trivial⟩
  · intro r bound
    change regN s r = (Tm.var (if r = 1 then 63 else r)).W (blockEnv s)
    by_cases ra : r = 1
    · subst r
      rfl
    · have ordinary : r ≠ 63 := by omega
      simp only [blockEnv, ra, ordinary, ite_false, Tm.W, Tm.eval, V.W]
  · intro k lt
    exact (Nat.not_lt_zero _ lt).elim

def confirms (rows : List Row) (fuel : Nat) (entry : Word) (post : Side → Bool) : Bool :=
  match symbolic rows fuel (blockSide entry) with
  | .next q => post q.side
  | _ => false

/-- Validate a symbolic observation and retrieve its representation at the
endpoint of the same concrete mixed-width prefix. -/
theorem replay {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Perm} {inside : NoCompiler.ISA.RV64.Mixed.State → Prop}
    {a z : NoCompiler.ISA.RV64.Mixed.State} {n fuel : Nat} {rows : List Row} {stop : Word} {post : Side → Bool}
    (check : checked img.fetch stop rows = true) (entry : a.integer.pc = first rows stop)
    (live : a.integer.exit = none)
    (covered : ∀ s, s.integer.pc ∈ rows.map Row.pc → inside s)
    (plan : confirms rows fuel (first rows stop) post = true)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Mixed.Step img P) inside n a z) :
    ∃ b m side, b.integer.pc = stop ∧ post side = true ∧
      Gen.Rep NoCompiler.ISA.RV64.Rel.Lowered.mach 1 (blockEnv a.integer) side b.integer ∧
      Core.Run.N (NoCompiler.ISA.RV64.Mixed.Step img P) inside m b z := by
  obtain ⟨b, m, events, atPc, _, _, lowered, suffix⟩ := lower_prefix check entry covered run
  have runs := symbolic_sound (rows := rows) (fuel := fuel) (blockRep entry live)
    (by change aligned 0 4; decide : aligned ((blockEnv a.integer).w 1) 4) lowered
  unfold confirms at plan
  split at plan
  · rename_i state result
    rw [result] at runs
    exact ⟨b, m, state.side, atPc, plan, NoCompiler.ISA.RV64.Rel.Lowered.rep_of_holds runs, suffix⟩
  · contradiction

#print axioms replay

end NoCompiler.ISA.RV64.Rel.MixedBlock
