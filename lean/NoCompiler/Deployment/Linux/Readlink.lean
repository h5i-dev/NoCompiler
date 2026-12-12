import NoCompiler.Deployment.Linux.Process
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux.Readlink
open NoCompiler.Rel

/-- A filesystem lookup supplies either the target bytes or an error
from pathname resolution, before any write to the user buffer. -/
inductive Lookup where
  | target (bytes : List Byte)
  | error (errno : Fin 4095)

def Path (permissions : Perm) (s : State) (name : List Byte) : Prop :=
  0 ∉ name ∧ name.length < 4096 ∧
    permissions.canRead (s.reg 11) (name.length + 1) ∧
    readBytes s.mem (s.reg 11) (name.length + 1) = name ++ [0]

def output (address : Word) (bytes : List Byte) : Effects :=
  ⟨BitVec.ofNat 64 bytes.length, [], [], [], bytes.zipIdx.map fun (value, i) =>
    (address + BitVec.ofNat 64 i, value)⟩

/-- Readlinkat for an accessible pathname and buffer. The lookup owns
directory-relative resolution and may supply an error. -/
inductive Call {OS : Type} (permissions : OS → Perm)
    (lookup : OS → Word → List Byte → Lookup)
    (os : OS) (s : State) : Outcome OS → Prop where
  | copy {name target : List Byte}
      (number : s.reg 17 = 78) (positive : 0 < (s.reg 13).toNat)
      (path : Path (permissions os) s name)
      (found : lookup os (s.reg 10) name = .target target)
      (writable : (permissions os).canWrite (s.reg 12) (target.take (s.reg 13).toNat).length) :
      Call permissions lookup os s
        (.returned os (output (s.reg 12) (target.take (s.reg 13).toNat)) [])
  | failure {name : List Byte} {errno : Fin 4095}
      (number : s.reg 17 = 78) (positive : 0 < (s.reg 13).toNat)
      (path : Path (permissions os) s name)
      (missing : lookup os (s.reg 10) name = .error errno) :
      Call permissions lookup os s
        (.returned os ⟨-(BitVec.ofNat 64 (errno.val + 1)), [], [], [], []⟩ [])

theorem path_unique {permissions : Perm} {s : State} {name other : List Byte}
    (left : Path permissions s name) (right : Path permissions s other) :
    name = other := by
  have prefixReads (m : Word → Byte) (p : Word) (n k : Nat) :
      (readBytes m p (n + k)).take n = readBytes m p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [Nat.succ_add]
      simp only [readBytes, List.take_succ_cons, ih]
  have noShorter {a b : List Byte} (ha : 0 ∉ a) (hb : 0 ∉ b)
      (readA : readBytes s.mem (s.reg 11) (a.length + 1) = a ++ [0])
      (readB : readBytes s.mem (s.reg 11) (b.length + 1) = b ++ [0])
      (shorter : a.length < b.length) : False := by
    let n := a.length + 1
    have fits : n ≤ b.length := by dsimp [n]; omega
    have take := prefixReads s.mem (s.reg 11) n (b.length + 1 - n)
    rw [Nat.add_sub_of_le (by omega : n ≤ b.length + 1), readB, readA,
      List.take_append_of_le_length fits] at take
    exact hb (List.mem_of_mem_take (take.symm ▸ List.mem_append_right _ (by simp)))
  have sameLength : name.length = other.length := by
    rcases Nat.lt_trichotomy name.length other.length with h | h | h
    · exact (noShorter left.1 right.1 left.2.2.2 right.2.2.2 h).elim
    · exact h
    · exact (noShorter right.1 left.1 right.2.2.2 left.2.2.2 h).elim
  have h := left.2.2.2
  rw [sameLength, right.2.2.2] at h
  exact List.append_cancel_right h.symm

inductive Matched {OS : Type} : Outcome OS → Outcome OS → Prop where
  | copied (l r : OS) (left right : Word) (bytes : List Byte) :
      Matched (.returned l (output left bytes) []) (.returned r (output right bytes) [])
  | error (l r : OS) (code : Word) :
      Matched (.returned l ⟨code, [], [], [], []⟩ []) (.returned r ⟨code, [], [], [], []⟩ [])

theorem match_call {OS : Type} {permissions : OS → Perm} {lookup : OS → Word → List Byte → Lookup}
    {l r : OS} {s t : State} {out : Outcome OS} {name : List Byte}
    (reply : Call permissions lookup l s out)
    (pathL : Path (permissions l) s name) (pathR : Path (permissions r) t name)
    (lookupEq : lookup l (s.reg 10) name = lookup r (t.reg 10) name)
    (capacity : s.reg 13 = t.reg 13) (number : t.reg 17 = 78)
    (fits : ∀ target, lookup r (t.reg 10) name = .target target →
      (permissions r).canWrite (t.reg 12) (target.take (t.reg 13).toNat).length) :
    ∃ other, Call permissions lookup r t other ∧ Matched out other := by
  cases reply with
  | @copy supplied target _ size path found _ =>
    cases path_unique pathL path
    have lookupR := lookupEq.symm.trans found
    have call := Call.copy number (capacity ▸ size) pathR lookupR (fits target lookupR)
    refine ⟨_, call, ?_⟩
    rw [capacity]
    exact .copied l r (s.reg 12) (t.reg 12) _
  | @failure supplied errno _ size path missing =>
    cases path_unique pathL path
    exact ⟨_, .failure number (capacity ▸ size) pathR (lookupEq.symm.trans missing), .error l r _⟩

#print axioms match_call

end NoCompiler.Deployment.Linux.Readlink
