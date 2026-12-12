import NoCompiler.Deployment.Linux.Process
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux.StackLimit
open NoCompiler.Rel

/-- Soft and hard RLIMIT_STACK values in the RV64 prlimit64 ABI.
The deployment supplies the actual pair. -/
structure Limit where
  soft : Word
  hard : Word
  valid : soft.toNat ≤ hard.toNat

def Query (s : State) : Prop :=
  s.reg 17 = 261 ∧ s.reg 10 = 0 ∧ s.reg 11 = 3 ∧ s.reg 12 = 0

def bytes (l : Limit) : List Byte :=
  (List.range 16).map fun i =>
    if i < 8 then BitVec.ofNat 8 (l.soft.toNat / 256 ^ i)
    else BitVec.ofNat 8 (l.hard.toNat / 256 ^ (i - 8))

def output (l : Limit) (address : Word) : Effects :=
  ⟨0, [], [], [], (bytes l).zipIdx.map fun (value, i) =>
    (address + BitVec.ofNat 64 i, value)⟩

theorem output_frame (l : Limit) (address : Word) (mem : Mem) {p : Word}
    (outside : ∀ i : Nat, i < 16 → address + BitVec.ofNat 64 i ≠ p) :
    (output l address).apply mem p = mem p := by
  apply Effects.frame
  rintro (⟨_, member, _⟩ | ⟨_, member, _⟩ | ⟨w, member, eq⟩)
  · simp [output] at member
  · simp [output] at member
  · obtain ⟨⟨value, i⟩, present, rfl⟩ := List.mem_map.mp member
    have get := List.mk_mem_zipIdx_iff_getElem?.mp present
    have fits : i < (bytes l).length := (List.getElem?_eq_some_iff.mp get).1
    have size : (bytes l).length = 16 := by simp [bytes]
    exact outside i (size ▸ fits) eq

/-- Self-query of RLIMIT_STACK with a null incoming limit pointer.
The only userspace writes are to the two-word result. -/
inductive Call {OS : Type} (limit : OS → Limit) (permissions : OS → Perm)
    (os : OS) (s : State) : Outcome OS → Prop where
  | query (covered : Query s) (dst : s.reg 13 = 0) :
      Call limit permissions os s (.returned os ⟨0, [], [], [], []⟩ [])
  | copy (covered : Query s) (dst : s.reg 13 ≠ 0)
      (writable : (permissions os).canWrite (s.reg 13) 16) :
      Call limit permissions os s (.returned os (output (limit os) (s.reg 13)) [])

noncomputable def request {OS : Type} (limit : OS → Limit) (permissions : OS → Perm)
    (base : OS → State → Outcome OS → Prop)
    (os : OS) (s : State) (out : Outcome OS) : Prop :=
  Call limit permissions os s out ∨ (¬ Query s ∧ base os s out)

theorem paired_copy {OS : Type} {limit : OS → Limit} {permissions : OS → Perm}
    {l r : OS} {s t : State} {out : Outcome OS}
    (left : Call limit permissions l s out) (right : Query t)
    (dstL : s.reg 13 ≠ 0) (dstR : t.reg 13 ≠ 0)

    (safeR : (permissions r).canWrite (t.reg 13) 16) :
    out = .returned l (output (limit l) (s.reg 13)) [] ∧
    Call limit permissions r t (.returned r (output (limit r) (t.reg 13)) []) := by
  refine ⟨?_, .copy right dstR safeR⟩
  cases left with
  | query _ h => exact (dstL h).elim
  | copy => rfl

#print axioms paired_copy

end NoCompiler.Deployment.Linux.StackLimit
