import NoCompiler.Deployment.Linux.Brk
open NoCompiler.ISA.RV64

/-! Permission projection for a successful Linux `mprotect(PROT_READ)`
over a complete writable mapping. Linux v6.12.41 `mm/mprotect.c` updates
the VMA and PTE permissions on success. This module projects a successful
outcome once supplied by a syscall model. It does not establish that the
request succeeds or provide the Linux failure outcomes. -/
namespace NoCompiler.Deployment.Linux
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Deployment.RV64

/-- Move selected complete writable regions into the readable view. -/
def downgrade (P : NoCompiler.Perm) (selected : List NoCompiler.Region) : NoCompiler.Perm :=
  ⟨P.rd ++ P.wr, P.wr.filter (fun r => !selected.contains r)⟩

theorem downgrade_readable (P : NoCompiler.Perm) (selected : List NoCompiler.Region) (a : Word) :
    (downgrade P selected).readable a ↔ P.readable a := by
  simp only [downgrade, Machine.Perm.readable, List.mem_append, List.mem_filter,
    Bool.not_eq_true', List.contains_eq_mem]
  constructor
  · rintro ⟨r, (hr | hr), mem⟩
    · exact ⟨r, hr, mem⟩
    · exact ⟨r, .inr hr.1, mem⟩
  · rintro ⟨r, hr, mem⟩
    exact ⟨r, .inl hr, mem⟩

theorem downgrade_writable (P : NoCompiler.Perm) (selected : List NoCompiler.Region) (a : Word) :
    (downgrade P selected).writable a ↔ ∃ r ∈ P.wr, r ∉ selected ∧ r.mem a := by
  simp [downgrade, Machine.Perm.writable, and_assoc]

theorem downgrade_writable_outside {P : NoCompiler.Perm} {selected : List NoCompiler.Region}
    {a : Word} (outside : ∀ r ∈ selected, ¬ r.mem a) :
    (downgrade P selected).writable a ↔ P.writable a := by
  rw [downgrade_writable]
  exact ⟨fun ⟨r, wr, _, mem⟩ => ⟨r, wr, mem⟩,
    fun ⟨r, wr, mem⟩ => ⟨r, wr, fun marked => outside r marked mem, mem⟩⟩

structure WholeMapping (P : NoCompiler.Perm) (r : NoCompiler.Region) : Prop where
  writable : r ∈ P.wr
  isolated : ∀ q ∈ P.wr, q ≠ r → ∀ a, r.mem a → ¬ q.mem a

theorem downgrade_not_writable {P : NoCompiler.Perm} {r : NoCompiler.Region} {a : Word}
    (mapping : WholeMapping P r) (inside : r.mem a) :
    ¬ (downgrade P [r]).writable a := by
  rw [downgrade_writable]
  rintro ⟨q, permission, unselected, address⟩
  exact mapping.isolated q permission (fun eq => unselected (by simp [eq])) a inside address

/-- The VM fragment represents base mappings and later heap grants separately.
Apply the identical whole-region permission operation to both sources. -/
def protectReadOnly (vm : NoCompiler.Deployment.Linux.Brk.VM) (r : NoCompiler.Region) : NoCompiler.Deployment.Linux.Brk.VM :=
  let P := downgrade vm.perm [r]
  {vm with initialPerm := P, heapPages := []}

theorem protectReadOnly_perm (vm : NoCompiler.Deployment.Linux.Brk.VM) (r : NoCompiler.Region) :
    (protectReadOnly vm r).perm = downgrade vm.perm [r] := rfl

/-- Checked projection of a successful whole-mapping read-only transition.
The byte backing and trace are preserved. The original writable mapping
becomes read-only, and other addresses keep their previous write access. -/
theorem protectReadOnly_success (s : State) {vm : NoCompiler.Deployment.Linux.Brk.VM} {r : NoCompiler.Region}
    (mapping : WholeMapping vm.perm r) :
    let next := protectReadOnly vm r
    let cpu := returnState s ⟨0, [], [], [], []⟩ []
    ReturnEffect (fun _ => False) s cpu ∧
      (∀ a, next.perm.readable a ↔ vm.perm.readable a) ∧
      (∀ a, r.mem a → ¬ next.perm.writable a) ∧
      (∀ a, ¬ r.mem a → (next.perm.writable a ↔ vm.perm.writable a)) ∧
      next.execRegions = vm.execRegions := by
  refine ⟨returnEffect_empty.mpr ⟨0, by simp only [returnState, List.append_nil]; rfl⟩,
    ?_, ?_, ?_, rfl⟩
  · exact downgrade_readable _ _
  · exact fun _ inside => downgrade_not_writable mapping inside
  · exact fun _ outside => downgrade_writable_outside (by
      intro q selected
      simp only [List.mem_singleton] at selected
      exact selected ▸ outside)

/-- The locally modeled shape is a full, non-executable writable mapping.
The full-mapping restriction permits a failure before its permission update
to retain the original permission state. A general multi-VMA mprotect can
change some mappings before failing and needs a different outcome model. -/
structure ReadOnlyRequest (vm : NoCompiler.Deployment.Linux.Brk.VM) (s : State) (r : NoCompiler.Region) : Prop where
  number : s.reg Reg.a7 = 226#64
  address : s.reg Reg.a0 = r.base
  length : (s.reg Reg.a1).toNat = r.size
  protection : s.reg Reg.a2 = 1#64
  alignedBase : r.base.toNat % 4096 = 0
  alignedLength : r.size % 4096 = 0
  positive : 0 < r.size
  addressSpace : r.base.toNat + r.size < 2 ^ 64
  mapping : WholeMapping vm.perm r
  nonExecutable : ∀ q ∈ vm.execRegions, ∀ a, r.mem a → ¬ q.mem a

/-- Receipt for a supported whole-mapping operation. Linux policy and VMA
update failure are inputs to this boundary. Only a failure reported before
the mapping was changed can be projected by the second constructor. -/
inductive ProtectReply where
  | applied
  | rejected (errno : Nat) (positive : 0 < errno) (bounded : errno ≤ 4095)

def applyProtectReply (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (r : NoCompiler.Region) :
    ProtectReply → Outcome NoCompiler.Deployment.Linux.LPSStartup.OS
  | .applied => .returned {os with vm := protectReadOnly os.vm r} ⟨0, [], [], [], []⟩ []
  | .rejected errno _ _ => .returned os ⟨-(BitVec.ofNat 64 errno), [], [], [], []⟩ []

/-- Extend the startup adapter with a provider for this specific operation.
The provider concerns kernel outcomes, while the adapter checks the request
shape and computes every CPU and permission effect. A provider with no
response gives an explicit model decline. -/
inductive WithReadOnly
    (provider : NoCompiler.Deployment.Linux.LPSStartup.OS → State → NoCompiler.Region → ProtectReply → Prop)
    (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (s : State) : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS → Prop where
  | base {out} (ordinary : s.reg Reg.a7 ≠ 226#64) (call : NoCompiler.Deployment.Linux.LPSStartup.Request os s out) :
      WithReadOnly provider os s out
  | protect {r reply} (request : ReadOnlyRequest os.vm s r)
      (response : provider os s r reply) :
      WithReadOnly provider os s (applyProtectReply os r reply)
  | unavailable (number : s.reg Reg.a7 = 226#64)
      (decline : ¬ ∃ r reply, ReadOnlyRequest os.vm s r ∧ provider os s r reply) :
      WithReadOnly provider os s (.unsupported 226#64)

theorem protect_available {provider} {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {s : State} {r : NoCompiler.Region}
    {reply : ProtectReply} (request : ReadOnlyRequest os.vm s r)
    (response : provider os s r reply) :
    WithReadOnly provider os s (applyProtectReply os r reply) ∧
      ∀ n, ¬ WithReadOnly provider os s (.unsupported n) := by
  refine ⟨.protect request response, ?_⟩
  intro n step
  generalize eq : Outcome.unsupported n = out at step
  cases step with
  | base other _ => exact other request.number
  | protect _ _ =>
    rename_i r' reply' request' provided'
    cases reply' <;> cases eq
  | unavailable _ no => exact no ⟨r, reply, request, response⟩

theorem protect_rejected_effect (c : Config NoCompiler.Deployment.Linux.LPSStartup.OS) (r : NoCompiler.Region)
    (errno : Nat) (positive : 0 < errno) (bounded : errno ≤ 4095) :
    applyOutcome c (applyProtectReply c.os r (.rejected errno positive bounded)) =
      .next ⟨{c.cpu with integer := c.cpu.integer.sysRet (-(BitVec.ofNat 64 errno))}, c.os⟩ := by
  simp only [applyProtectReply, applyOutcome, returnState, List.append_nil]
  rfl

#print axioms protect_available
#print axioms protect_rejected_effect
#print axioms protectReadOnly_success
end NoCompiler.Deployment.Linux
