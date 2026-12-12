import NoCompiler.Deployment.Linux.Brk
import NoCompiler.Deployment.Linux.SequentialFence
import NoCompiler.Deployment.Linux.Write
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux.AnonymousMmap
open NoCompiler.Rel
open NoCompiler

/-- Private, read/write anonymous allocations with zero file offset.
The non-fixed address argument is a hint. -/
def Request (s : State) : Prop :=
  s.reg 17 = 222 ∧ s.reg 11 ≠ 0 ∧ s.reg 12 = 3 ∧ s.reg 13 = 0x22 ∧ s.reg 15 = 0

def mappingSize (s : State) : Nat := ((s.reg 11).toNat + 4095) / 4096 * 4096

/-- Project the historical LPS anonymous read/write placement into the
current byte backing and region permissions. The offset is page aligned,
the allocation fits the modeled budget, and it overlaps no existing map. -/
def CanMap (vm : NoCompiler.Deployment.Linux.Brk.VM) (s : State) (base : Word) : Prop :=
  let size := mappingSize s
  4096 ≤ base.toNat ∧ base.toNat % 4096 = 0 ∧
    base.toNat + size ≤ vm.initialSp.toNat - 8388608 ∧
    (vm.liveGrants.map (·.size)).sum + size ≤ vm.vmLimit ∧
    ∀ r ∈ vm.reserved ++ vm.liveGrants ++ vm.heapPages ++ vm.initialPerm.rd ++
        vm.initialPerm.wr ++ vm.execRegions,
      ¬ (base.toNat < r.base.toNat + r.size ∧ r.base.toNat < base.toNat + size)

def allocate (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (region : Region) : NoCompiler.Deployment.Linux.LPSStartup.OS :=
  { os with vm := { os.vm with
      liveGrants := region :: os.vm.liveGrants
      initialPerm := { os.vm.initialPerm with wr := region :: os.vm.initialPerm.wr } } }

/-- The covered fragment admits allocation failure and zero-backed successful
allocations. Requests outside the fragment are handled by the base model. -/
inductive Call (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (s : State) : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS → Prop where
  | failure (request : Request s) :
      Call os s (.returned os ⟨0xfffffffffffffff4#64, [], [], [], []⟩ [])
  | success {base : Word} (request : Request s) (free : CanMap os.vm s base) :
      Call os s (.returned (allocate os ⟨base, mappingSize s⟩)
        ⟨base, [], [⟨base, mappingSize s⟩], [], []⟩ [])

def extend (base : NoCompiler.Deployment.Linux.LPSStartup.OS → State → Outcome NoCompiler.Deployment.Linux.LPSStartup.OS → Prop)
    (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (s : State) (out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS) : Prop :=
  Call os s out ∨ (¬ Request s ∧ base os s out)

/-- Compose the anonymous mapping fragment and the single-hart FENCE
semantics with the existing Linux process and response-selection APIs. -/
def machine (img : NoCompiler.ISA.RV64.Mixed.Image)
    (pick : NoCompiler.Deployment.Linux.LPSStartup.OS → State → Outcome NoCompiler.Deployment.Linux.LPSStartup.OS) :
    Config NoCompiler.Deployment.Linux.LPSStartup.OS → Result NoCompiler.Deployment.Linux.LPSStartup.OS → Prop :=
  SequentialFence img (fun os => os.vm.canFetch)
    (Step img (fun os => os.vm.perm) (fun os => os.vm.canFetch)
      (Resolved (extend NoCompiler.Deployment.Linux.LPSStartup.Request) pick))

theorem execution_deterministic {img : NoCompiler.ISA.RV64.Mixed.Image}
    {pick : NoCompiler.Deployment.Linux.LPSStartup.OS → State → Outcome NoCompiler.Deployment.Linux.LPSStartup.OS} :
    Core.Det (Execution.step (machine img pick)) Execution.running :=
  Execution.step_det (SequentialFence.deterministic (fun _ _ _ => resolved_step_det))

theorem execution_trace_mono {img : NoCompiler.ISA.RV64.Mixed.Image}
    {pick : NoCompiler.Deployment.Linux.LPSStartup.OS → State → Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s t : Execution NoCompiler.Deployment.Linux.LPSStartup.OS} (step : Execution.step (machine img pick) s t) :
    Core.TracePrefix s.trace t.trace :=
  Execution.trace_mono
    (fun _ _ => SequentialFence.trace_mono (fun _ _ => step_trace)) step

/-- Deployment fragment with VM allocation, sequential FENCE and write I/O. -/
def ioMachine (img : NoCompiler.ISA.RV64.Mixed.Image)
    (pick : NoCompiler.Deployment.Linux.LPSStartup.OS → State → Outcome NoCompiler.Deployment.Linux.LPSStartup.OS) :
    Config NoCompiler.Deployment.Linux.LPSStartup.OS → Result NoCompiler.Deployment.Linux.LPSStartup.OS → Prop :=
  SequentialFence img (fun os => os.vm.canFetch)
    (Step img (fun os => os.vm.perm) (fun os => os.vm.canFetch)
      (Resolved (withWrite (fun os => os.vm.perm) (extend NoCompiler.Deployment.Linux.LPSStartup.Request)) pick))

theorem io_deterministic {img : NoCompiler.ISA.RV64.Mixed.Image}
    {pick : NoCompiler.Deployment.Linux.LPSStartup.OS → State → Outcome NoCompiler.Deployment.Linux.LPSStartup.OS} :
    Core.Det (Execution.step (ioMachine img pick)) Execution.running :=
  Execution.step_det (SequentialFence.deterministic (fun _ _ _ => resolved_step_det))

theorem io_active {img : NoCompiler.ISA.RV64.Mixed.Image}
    {pick : NoCompiler.Deployment.Linux.LPSStartup.OS → State → Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    {c : Config NoCompiler.Deployment.Linux.LPSStartup.OS} {out : Result NoCompiler.Deployment.Linux.LPSStartup.OS}
    (edge : ioMachine img pick c out) : c.cpu.integer.exit = none := by
  cases edge with
  | fence _ _ live => exact live
  | other _ base =>
    cases base with
    | syscall _ _ live _ => exact live
    | hardware _ _ _ _ hw =>
      cases hw with
      | exec _ _ live _ _ => exact live

theorem io_trace_mono {img : NoCompiler.ISA.RV64.Mixed.Image}
    {pick : NoCompiler.Deployment.Linux.LPSStartup.OS → State → Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    {s t : Execution NoCompiler.Deployment.Linux.LPSStartup.OS} (step : Execution.step (ioMachine img pick) s t) :
    Core.TracePrefix s.trace t.trace :=
  Execution.trace_mono
    (fun _ _ => SequentialFence.trace_mono (fun _ _ => step_trace)) step

theorem covered_request {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {s : State} (request : Request s) :
    (∃ out, extend NoCompiler.Deployment.Linux.LPSStartup.Request os s out) ∧
      ∀ n, ¬ extend NoCompiler.Deployment.Linux.LPSStartup.Request os s (.unsupported n) := by
  refine ⟨⟨_, .inl (.failure request)⟩, ?_⟩
  intro n reply
  rcases reply with h | ⟨outside, _⟩
  · cases h
  · exact outside request

/-- The two sides may choose different free addresses. Matching the
result class and allocated length suffices to identify the new ranges. -/
inductive MatchingMap (size : Nat) : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS → Outcome NoCompiler.Deployment.Linux.LPSStartup.OS → Prop
  | failure (l r : NoCompiler.Deployment.Linux.LPSStartup.OS) :
      MatchingMap size (.returned l ⟨0xfffffffffffffff4#64, [], [], [], []⟩ [])
        (.returned r ⟨0xfffffffffffffff4#64, [], [], [], []⟩ [])
  | success (l r : NoCompiler.Deployment.Linux.LPSStartup.OS) (baseL baseR : Word) :
      MatchingMap size
        (.returned (allocate l ⟨baseL, size⟩) ⟨baseL, [], [⟨baseL, size⟩], [], []⟩ [])
        (.returned (allocate r ⟨baseR, size⟩) ⟨baseR, [], [⟨baseR, size⟩], [], []⟩ [])

theorem match_call {l r : NoCompiler.Deployment.Linux.LPSStartup.OS} {s t : State} {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (reply : Call l s out) (rightRequest : Request t)
    (sameSize : mappingSize s = mappingSize t)
    (rightFree : ∃ base, CanMap r.vm t base) :
    ∃ outR, Call r t outR ∧ MatchingMap (mappingSize s) out outR := by
  cases reply with
  | failure _ => exact ⟨_, .failure rightRequest, .failure l r⟩
  | @success baseL _ _ =>
    obtain ⟨baseR, free⟩ := rightFree
    refine ⟨_, .success rightRequest free, ?_⟩
    rw [← sameSize]
    exact .success l r baseL baseR

end NoCompiler.Deployment.Linux.AnonymousMmap
