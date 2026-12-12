import NoCompiler.Deployment.Linux.Process
open NoCompiler.ISA.RV64

/-!
RV64 `brk` query and nonshrinking allocation on the eagerly backed VM
fragment. Projected from Theorem Labs LPS (MIT), pinned at
f1006fe8178338a499b5e5c41be83006c4edd058, `Sys/Mm/Mmap.v` and `State.v`.
The bounds and refused outcome are those of `brk_r_ok` and `brk_grow_ok`;
logical grants and page zeroing are separate, as in `brk_maps_next` and
`brk_zeros`. The historical Lean port's `brk_covers` relates the break
result and ranges but has no whole-VM theorem. This module works in the
fragment before any lazy allocation or protection change. Shrinking and
unimplemented requests are explicit model declines.
-/
namespace NoCompiler.Deployment.Linux.Brk
open NoCompiler.Rel
open NoCompiler NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64

structure VM where
  startBrk : Word
  currentBrk : Word
  initialSp : Word
  vmLimit : Nat
  reserved : List Region
  liveGrants : List Region
  initialPerm : Perm
  execRegions : List Region
  heapPages : List Region

def VM.perm (vm : VM) : Perm :=
  { vm.initialPerm with wr := vm.heapPages ++ vm.initialPerm.wr }

def VM.canFetch (vm : VM) (pc : Word) (width : NoCompiler.ISA.RV64.Mixed.Width) : Prop :=
  ∃ r ∈ vm.execRegions, r.covers pc width.bytes.toNat

private def pageUp (n : Nat) : Nat := (n + 4095) / 4096 * 4096

def growPages (old result : Word) : List Region :=
  let lo := pageUp old.toNat
  let hi := pageUp result.toNat
  if lo < hi then [⟨BitVec.ofNat 64 lo, hi - lo⟩] else []

private def regionFree (maps : List Region) (base : Word) (size : Nat) : Prop :=
  ∀ r ∈ maps, ¬ (base.toNat < r.base.toNat + r.size ∧ r.base.toNat < base.toNat + size)

def CanGrow (vm : VM) (result : Word) : Prop :=
  let lo := pageUp vm.currentBrk.toNat
  let hi := pageUp result.toNat
  ((vm.liveGrants.map (·.size)).sum + (result.toNat - vm.currentBrk.toNat) ≤ vm.vmLimit) ∧
    (lo < hi → (hi : Int) ≤ (vm.initialSp.toNat : Int) - 8388608 ∧
      regionFree (vm.reserved ++ vm.liveGrants) (BitVec.ofNat 64 lo) (hi + 4096 - lo))

private def reply (result : Word) : Effects := ⟨result, [], [], [], []⟩

def grant (vm : VM) (result : Word) : VM :=
  { vm with currentBrk := result
            liveGrants := ⟨vm.currentBrk, result.toNat - vm.currentBrk.toNat⟩ :: vm.liveGrants
            heapPages := growPages vm.currentBrk result ++ vm.heapPages }

def Declines (vm : VM) (s : State) : Prop :=
  s.reg Reg.a7 ≠ 214#64 ∨
    (s.reg Reg.a0 ≠ 0 ∧ vm.startBrk ≤ s.reg Reg.a0 ∧
      (vm.currentBrk = 0 ∨ s.reg Reg.a0 < vm.currentBrk))

/-- Query and invalid requests return the old break. For a valid
nonshrinking request the old break is always admissible, and growth is
also admissible when LPS's eager allocation gates permit it. -/
inductive Call (vm : VM) (s : State) : Outcome VM → Prop where
  | query (number : s.reg Reg.a7 = 214#64)
      (arg : s.reg Reg.a0 = 0 ∨ s.reg Reg.a0 < vm.startBrk) :
      Call vm s (.returned vm (reply vm.currentBrk) [])
  | unchanged (number : s.reg Reg.a7 = 214#64)
      (arg : s.reg Reg.a0 ≠ 0) (min : vm.startBrk ≤ s.reg Reg.a0)
      (old : vm.currentBrk ≠ 0) (order : vm.currentBrk ≤ s.reg Reg.a0) :
      Call vm s (.returned vm (reply vm.currentBrk) [])
  | grow (number : s.reg Reg.a7 = 214#64)
      (arg : s.reg Reg.a0 ≠ 0) (min : vm.startBrk ≤ s.reg Reg.a0)
      (old : vm.currentBrk ≠ 0) (order : vm.currentBrk < s.reg Reg.a0)
      (ok : CanGrow vm (s.reg Reg.a0)) :
      Call vm s (.returned (grant vm (s.reg Reg.a0))
        { reply (s.reg Reg.a0) with zero := growPages vm.currentBrk (s.reg Reg.a0) } [])
  | unsupported (declined : Declines vm s) :
      Call vm s (.unsupported (s.reg Reg.a7))

theorem query_unique {vm : VM} {s : State} {out : Outcome VM}
    (number : s.reg Reg.a7 = 214#64) (arg : s.reg Reg.a0 = 0) (call : Call vm s out) :
    out = .returned vm (reply vm.currentBrk) [] := by
  cases call with
  | query => rfl
  | unchanged _ nonzero => exact (nonzero arg).elim
  | grow _ nonzero => exact (nonzero arg).elim
  | unsupported declined =>
    rcases declined with other | shape
    · exact (other number).elim
    · exact (shape.1 arg).elim

theorem query_return {vm : VM} {s : State}
    (number : s.reg Reg.a7 = 214#64) (arg : s.reg Reg.a0 = 0) :
    ∃ e, Call vm s (.returned vm e []) ∧
      returnState s e [] = s.sysRet vm.currentBrk := by
  refine ⟨reply vm.currentBrk, .query number (.inl arg), ?_⟩
  simp only [returnState, List.append_nil]
  rfl

theorem returned_frame {vm vm' : VM} {s : State} {e : Effects} {events}
    (call : Call vm s (.returned vm' e events)) :
    events = [] ∧ ReturnEffect e.touches s (returnState s e events) := by
  cases call <;> exact ⟨rfl, returnState_effect _ _⟩

/-- Both existence of a return and absence of a declined outcome for the
implemented startup fragment. This is a request-shape lemma, not a
reachability theorem about the executable. -/
theorem supported_request {vm : VM} {s : State} (number : s.reg Reg.a7 = 214#64)
    (shape : (s.reg Reg.a0 = 0 ∨ s.reg Reg.a0 < vm.startBrk) ∨
      (vm.currentBrk ≠ 0 ∧ vm.currentBrk ≤ s.reg Reg.a0)) :
    (∃ out, Call vm s out) ∧ ∀ n, ¬ Call vm s (.unsupported n) := by
  have classified : (s.reg Reg.a0 = 0 ∨ s.reg Reg.a0 < vm.startBrk) ∨
      (s.reg Reg.a0 ≠ 0 ∧ vm.startBrk ≤ s.reg Reg.a0 ∧
        vm.currentBrk ≠ 0 ∧ vm.currentBrk ≤ s.reg Reg.a0) := by
    by_cases zero : s.reg Reg.a0 = 0
    · exact .inl (.inl zero)
    by_cases invalid : s.reg Reg.a0 < vm.startBrk
    · exact .inl (.inr invalid)
    · rcases shape with disj | good
      · exact (disj.elim zero invalid).elim
      · exact .inr ⟨zero, by bv_omega, good⟩
  constructor
  · rcases classified with query | ⟨nonzero, min, old, order⟩
    · exact ⟨_, .query number query⟩
    · exact ⟨_, .unchanged number nonzero min old order⟩
  · intro n call
    cases call with
    | unsupported declined =>
      rcases declined with other | ⟨nonzero, min, bad⟩
      · exact other number
      rcases classified with query | ⟨_, _, old, order⟩
      · exact query.elim nonzero (fun lt => by bv_omega)
      · exact bad.elim old (fun lt => by bv_omega)

#print axioms query_unique
#print axioms query_return
#print axioms returned_frame
#print axioms supported_request
end NoCompiler.Deployment.Linux.Brk

/-! The initial single-task boundary, using the historical Lean port of
LPS `Sys/Kernel/Fork.v:set_tid_address_spec` and `Sys/Kernel/Exit.v:exit_spec`
at the same pin. The event projection keeps the exit status and the
existing I/O event type. No filesystem outcome is inferred. -/
namespace NoCompiler.Deployment.Linux.LPSStartup
open NoCompiler.Rel
open NoCompiler NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64

structure OS where
  vm : NoCompiler.Deployment.Linux.Brk.VM
  tid : Option Word
  halted : Option Word

private def noBytes (result : Word) : Effects := ⟨result, [], [], [], []⟩

private def exitStatus (s : State) : Word := s.reg Reg.a0 &&& 255#64

inductive Request (os : OS) (s : State) : Outcome OS → Prop where
  | brk {vm' effects events}
      (call : NoCompiler.Deployment.Linux.Brk.Call os.vm s (.returned vm' effects events)) :
      Request os s (.returned {os with vm := vm'} effects events)
  | brkUnsupported (number : s.reg Reg.a7 = 214#64)
      (call : NoCompiler.Deployment.Linux.Brk.Call os.vm s (.unsupported 214#64)) :
      Request os s (.unsupported (s.reg Reg.a7))
  | tidKnown {tid} (number : s.reg Reg.a7 = 96#64) (known : os.tid = some tid) :
      Request os s (.returned os (noBytes tid) [])
  | tidAssigned {tid} (number : s.reg Reg.a7 = 96#64) (unknown : os.tid = none)
      (inRange : 0 < tid.toNat ∧ tid.toNat < 2 ^ 22) :
      Request os s (.returned {os with tid := some tid} (noBytes tid) [])
  | exit (number : s.reg Reg.a7 = 93#64 ∨ s.reg Reg.a7 = 94#64) :
      Request os s (.exited {os with halted := some (exitStatus s)} (exitStatus s) [])
  | unsupported (other : s.reg Reg.a7 ≠ 214#64 ∧ s.reg Reg.a7 ≠ 96#64 ∧
      s.reg Reg.a7 ≠ 93#64 ∧ s.reg Reg.a7 ≠ 94#64) :
      Request os s (.unsupported (s.reg Reg.a7))

theorem set_tid_address_supported {os : OS} {s : State} (number : s.reg Reg.a7 = 96#64) :
    ∃ os' e, Request os s (.returned os' e []) ∧
      returnState s e [] = s.sysRet e.result ∧ os'.tid = some e.result := by
  cases known : os.tid with
  | none =>
    refine ⟨{os with tid := some 1}, noBytes 1, .tidAssigned number known (by decide), ?_, rfl⟩
    simp only [returnState, List.append_nil]
    rfl
  | some tid =>
    refine ⟨os, noBytes tid, .tidKnown number known, ?_, known⟩
    simp only [returnState, List.append_nil]
    rfl

theorem mprotect_unsupported {os : OS} {s : State} (number : s.reg Reg.a7 = 226#64) :
    Request os s (.unsupported 226#64) := by
  have declined : Request os s (.unsupported (s.reg Reg.a7)) := by
    apply Request.unsupported
    rw [number]
    decide
  rwa [number] at declined

theorem exit_projects {c : Config OS} (number : c.cpu.integer.reg Reg.a7 = 93#64 ∨
    c.cpu.integer.reg Reg.a7 = 94#64) :
    let status := c.cpu.integer.reg Reg.a0 &&& 255#64
    let out := Outcome.exited {c.os with halted := some status} status []
    Request c.os c.cpu.integer out ∧ ∃ dest, applyOutcome c out = .next dest ∧
      dest.cpu.integer.exit = some status ∧
      dest.cpu.integer.trace = c.cpu.integer.trace ++ [.exit status] ∧
      dest.cpu.integer.mem = c.cpu.integer.mem := by
  refine ⟨.exit number, _, rfl, rfl, ?_, rfl⟩
  simp

theorem brk_dispatch_supported {os : OS} {s : State}
    (number : s.reg Reg.a7 = 214#64)
    (shape : (s.reg Reg.a0 = 0 ∨ s.reg Reg.a0 < os.vm.startBrk) ∨
      (os.vm.currentBrk ≠ 0 ∧ os.vm.currentBrk ≤ s.reg Reg.a0)) :
    ∀ n, ¬ Request os s (.unsupported n) := by
  intro n request
  cases request with
  | brkUnsupported _ call => exact (NoCompiler.Deployment.Linux.Brk.supported_request number shape).2 _ call
  | unsupported other => exact other.1 number

#print axioms brk_dispatch_supported
#print axioms set_tid_address_supported
#print axioms mprotect_unsupported
#print axioms exit_projects
end NoCompiler.Deployment.Linux.LPSStartup
