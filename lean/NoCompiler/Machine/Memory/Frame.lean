import NoCompiler.Machine.Memory.Access

/-! Endpoint frames over byte memories and transport of memory predicates. -/
namespace NoCompiler.Machine
/-- A byte set represented by a union of machine regions. Used for both reads
    of a Lean predicate and upper bounds on writes. -/
abbrev Footprint := List (Machine.Region 64)

namespace Footprint

def mem (regions : Footprint) (x : BitVec 64) : Prop := ∃ r ∈ regions, r.mem x

def Sub (small large : Footprint) : Prop := ∀ x, mem small x → mem large x

def Disjoint (reads writes : Footprint) : Prop := ∀ x, mem reads x → ¬ mem writes x

end Footprint

/-- Endpoint byte agreement outside the supplied write support. -/
def MemoryFrameOn {Addr : Type} (writes : Addr → Prop)
    (before after : Addr → Machine.Byte) : Prop :=
  ∀ x, ¬ writes x → after x = before x

/-- A memory predicate determined by its read support. -/
def ReadsOnlyOn {Addr : Type} (reads : Addr → Prop)
    (P : (Addr → Machine.Byte) → Prop) : Prop :=
  ∀ ⦃m m'⦄, (∀ x, reads x → m' x = m x) → P m → P m'

theorem MemoryFrameOn.transport {Addr : Type} {reads writes : Addr → Prop}
    {before after : Addr → Machine.Byte} {P : (Addr → Machine.Byte) → Prop}
    (frame : MemoryFrameOn writes before after) (locality : ReadsOnlyOn reads P)
    (disjoint : ∀ x, reads x → ¬ writes x) (initial : P before) : P after :=
  locality (fun x hx => frame x (disjoint x hx)) initial

theorem MemoryFrameOn.union {Addr : Type} {a b : Addr → Prop} {s t u : Addr → Machine.Byte}
    (first : MemoryFrameOn a s t) (second : MemoryFrameOn b t u) :
    MemoryFrameOn (fun x => b x ∨ a x) s u :=
  fun x outside => (second x (fun hit => outside (.inl hit))).trans
    (first x (fun hit => outside (.inr hit)))

/-- Endpoint byte agreement outside a union of 64-bit machine regions. -/
def MemoryFrame (writes : Footprint) (before after : BitVec 64 → Machine.Byte) : Prop :=
  MemoryFrameOn (Footprint.mem writes) before after

/-- A memory predicate determined by a union of 64-bit machine regions. -/
def ReadsOnly (reads : Footprint) (P : (BitVec 64 → Machine.Byte) → Prop) : Prop :=
  ReadsOnlyOn (Footprint.mem reads) P

theorem MemoryFrame.transport {reads writes : Footprint} {before after : BitVec 64 → Machine.Byte}
    {P : (BitVec 64 → Machine.Byte) → Prop} (frame : MemoryFrame writes before after)
    (locality : ReadsOnly reads P) (disjoint : Footprint.Disjoint reads writes)
    (initial : P before) : P after :=
  MemoryFrameOn.transport frame locality disjoint initial

theorem MemoryFrame.weaken {a b : Footprint} {s t : BitVec 64 → Machine.Byte}
    (frame : MemoryFrame a s t) (cover : Footprint.Sub a b) : MemoryFrame b s t :=
  fun x outside => frame x (fun member => outside (cover x member))

theorem MemoryFrame.append {a b : Footprint} {s t u : BitVec 64 → Machine.Byte}
    (first : MemoryFrame a s t) (second : MemoryFrame b t u) : MemoryFrame (b ++ a) s u := by
  intro x outside
  exact (second x (fun ⟨r, hr, hx⟩ => outside ⟨r, List.mem_append_left _ hr, hx⟩)).trans
    (first x (fun ⟨r, hr, hx⟩ => outside ⟨r, List.mem_append_right _ hr, hx⟩))

/-- Preserve a memory property established at the intermediate cutpoint, and
    accumulate both endpoint effects. The first phase may create the property. -/
theorem MemoryFrame.after_cut {s t u : BitVec 64 → Machine.Byte} {reads beforeWrites suffix : Footprint}
    {P : (BitVec 64 → Machine.Byte) → Prop} (before : MemoryFrame beforeWrites s t)
    (after : MemoryFrame suffix t u) (locality : ReadsOnly reads P)
    (disjoint : Footprint.Disjoint reads suffix) (fresh : P t) :
    P u ∧ MemoryFrame (suffix ++ beforeWrites) s u :=
  ⟨after.transport locality disjoint fresh, before.append after⟩

end NoCompiler.Machine