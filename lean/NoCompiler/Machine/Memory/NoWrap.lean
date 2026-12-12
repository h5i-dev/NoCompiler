import NoCompiler.Machine.Memory.Access

namespace NoCompiler.Machine

/-- The region does not wrap around the address space (review item 7): required of allocations,
    stack frames and ELF segments; `Region.mem` itself stays modular. -/
def Region.NoWrap {w : Nat} (r : Region w) : Prop := r.base.toNat + r.size ≤ 2 ^ w

theorem Region.mem_iff_of_noWrap {w : Nat} {r : Region w} (h : r.NoWrap) (x : BitVec w) :
    r.mem x ↔ r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size :=
  sub_lt_iff x r.base r.size h

end NoCompiler.Machine
