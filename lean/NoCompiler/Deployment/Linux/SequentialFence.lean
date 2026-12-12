import NoCompiler.Deployment.Linux.Observable
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux
open NoCompiler.Rel
open NoCompiler

/-- The base FENCE encoding. FENCE.I and other memory-ordering
instructions require their own semantics. -/
def isFence (img : NoCompiler.ISA.RV64.Mixed.Image) (pc : Word) : Prop :=
  ∃ word, img.fetch pc = some (.ordinary, word) ∧
    word &&& 0xf000707f#32 = 0x0000000f#32

/-- For a single hart with sequential memory and no concurrent device
observer, FENCE advances the PC and preserves the rest of the state. -/
def fenceSuccessor {OS : Type} (c : Config OS) : Config OS :=
  { c with cpu := { c.cpu with integer := c.cpu.integer.setPc (c.cpu.integer.pc + 4) } }

/-- Enable sequential FENCE on an existing process model. Fetch grants
and liveness are checked even when the base model has no FENCE rule. -/
inductive SequentialFence {OS : Type} (img : NoCompiler.ISA.RV64.Mixed.Image)
    (fetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop)
    (base : Config OS → Result OS → Prop) : Config OS → Result OS → Prop where
  | other {c out} (ordinary : ¬ isFence img c.cpu.integer.pc) (step : base c out) :
      SequentialFence img fetch base c out
  | fence {c} (instruction : isFence img c.cpu.integer.pc)
      (allowed : fetch c.os c.cpu.integer.pc .ordinary) (live : c.cpu.integer.exit = none) :
      SequentialFence img fetch base c (.next (fenceSuccessor c))

private theorem fence_decode {word : BitVec 32}
    (mask : word &&& 0xf000707f#32 = 0x0000000f#32) :
    NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, word) = some (.unmodeled (.ordinary, word)) := by
  have intersect (m : BitVec 32) (sub : 0xf000707f#32 &&& m = m) :
      word &&& m = 15#32 &&& m := by
    have h := congrArg (fun x => x &&& m) mask
    simpa only [BitVec.and_assoc, sub] using h
  have opcodeBits : word &&& 0x7f#32 = 15#32 := intersect 0x7f (by decide)
  have functBits : (word >>> 12) &&& 7#32 = 0#32 := by
    have h := congrArg (fun x : BitVec 32 => x >>> (12 : Nat)) (intersect 0x7000 (by decide))
    rw [BitVec.ushiftRight_and_distrib] at h
    exact h
  have opcode : word.toNat % 128 = 15 := by
    have h := congrArg BitVec.toNat opcodeBits
    rw [BitVec.toNat_and, BitVec.toNat_ofNat] at h
    rw [show (127 % 2 ^ 32 : Nat) = 2 ^ 7 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at h
    exact h
  have funct : (word.toNat >>> 12) % 8 = 0 := by
    have h := congrArg BitVec.toNat functBits
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] at h
    rw [show (7 % 2 ^ 32 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at h
    exact h
  simp [NoCompiler.ISA.RV64.Mixed.decodeFetched, NoCompiler.ISA.RV64.Mixed.decodeOrdinary, NoCompiler.ISA.RV64.Mixed.unmodeledClass,
    opcode]
  exact funct

/-- An admitted ordinary hardware step cannot be intercepted by the
sequential FENCE adapter. -/
theorem step_not_fence {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image} {perm : OS → Perm}
    {canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → Outcome OS → Prop} {c : Config OS} {out : Result OS}
    (edge : Step img perm canFetch syscall c out) : ¬ isFence img c.cpu.integer.pc := by
  rintro ⟨word, fetched, mask⟩
  cases edge with
  | hardware fetch _ decoded supported _ =>
    rw [fetched] at fetch
    cases Option.some.inj fetch
    rw [fence_decode mask] at decoded
    exact supported _ (Option.some.inj decoded.symm)
  | syscall fetch _ _ _ =>
    rw [fetched] at fetch
    have same := congrArg Prod.snd (Option.some.inj fetch)
    change word = 0x73 at same
    subst word
    contradiction

theorem SequentialFence.deterministic {OS : Type} {img fetch}
    {base : Config OS → Result OS → Prop}
    (det : ∀ c u v, base c u → base c v → u = v) :
    ∀ c u v, SequentialFence img fetch base c u → SequentialFence img fetch base c v → u = v := by
  intro c u v left right
  cases left with
  | other no step =>
    cases right with
    | other _ step' => exact det _ _ _ step step'
    | fence yes _ _ => exact (no yes).elim
  | fence yes _ _ =>
    cases right with
    | other no _ => exact (no yes).elim
    | fence _ _ _ => rfl

theorem SequentialFence.trace_mono {OS : Type} {img fetch}
    {base : Config OS → Result OS → Prop}
    (monotone : ∀ c t, base c (.next t) → Core.TracePrefix c.cpu.integer.trace t.cpu.integer.trace)
    {c t : Config OS} (step : SequentialFence img fetch base c (.next t)) :
    Core.TracePrefix c.cpu.integer.trace t.cpu.integer.trace := by
  cases step with
  | other _ step => exact monotone _ _ step
  | fence _ _ _ => exact ⟨[], by simp [fenceSuccessor, NoCompiler.ISA.RV64.State.setPc]⟩

end NoCompiler.Deployment.Linux
