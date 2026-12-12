import Person.Generated.Scan.Parsed
import Person.Program.Replacement.OneShot.Targets
import NoCompiler.Rel.Replacement.Mixed.Address.FileScan

namespace Person.Program.Replacement.OneShot.FileTargets
open NoCompiler.Deployment NoCompiler.Rel.ReplaceMixed
open Person.Program.Original (origTree segs)
open Person.Program.Replacement.OneShot.Targets (fileMatches)

def target (value : Nat) : Bool :=
  let n := value / 2 * 2
  decide ((0x8dbf4 ≤ n ∧ n < 0x8dc80) ∨ (0x8d3e8 ≤ n ∧ n < 0x8d3ec) ∨
    (0x10e000 ≤ n ∧ n < 0x10e624) ∨ n = 0xb0662 ∨ n = 0xd3048 ∨ n = 0xd30c8)

private def highFilter (high : Nat) : Bool :=
  decide (high = 8 ∨ high = 11 ∨ high = 13 ∨ high = 16)

private theorem target_high (n : Nat) (hn : target n = true) :
    highFilter (n / 65536) = true := by
  simp only [target, highFilter, decide_eq_true_eq] at hn ⊢
  omega

private abbrev check := fileTargetLeaf highFilter target fileMatches

section
set_option maxRecDepth 100000
private theorem walk_0 : walkT check 0x0 0x4000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_1 : walkT check 0x4000 0x8000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_2 : walkT check 0x8000 0xc000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_3 : walkT check 0xc000 0x10000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_4 : walkT check 0x10000 0x14000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_5 : walkT check 0x14000 0x18000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_6 : walkT check 0x18000 0x1c000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_7 : walkT check 0x1c000 0x20000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_8 : walkT check 0x20000 0x24000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_9 : walkT check 0x24000 0x28000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_10 : walkT check 0x28000 0x2c000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_11 : walkT check 0x2c000 0x30000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_12 : walkT check 0x30000 0x34000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_13 : walkT check 0x34000 0x38000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_14 : walkT check 0x38000 0x3c000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_15 : walkT check 0x3c000 0x40000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_16 : walkT check 0x40000 0x44000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_17 : walkT check 0x44000 0x48000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_18 : walkT check 0x48000 0x4c000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_19 : walkT check 0x4c000 0x50000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_20 : walkT check 0x50000 0x54000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_21 : walkT check 0x54000 0x58000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_22 : walkT check 0x58000 0x5c000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_23 : walkT check 0x5c000 0x60000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_24 : walkT check 0x60000 0x64000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_25 : walkT check 0x64000 0x68000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_26 : walkT check 0x68000 0x6c000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_27 : walkT check 0x6c000 0x70000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_28 : walkT check 0x70000 0x74000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_29 : walkT check 0x74000 0x78000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_30 : walkT check 0x78000 0x7c000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_31 : walkT check 0x7c000 0x80000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_32 : walkT check 0x80000 0x84000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_33 : walkT check 0x84000 0x88000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_34 : walkT check 0x88000 0x8c000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_35 : walkT check 0x8c000 0x90000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_36 : walkT check 0x90000 0x94000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_37 : walkT check 0x94000 0x98000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_38 : walkT check 0x98000 0x9c000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_39 : walkT check 0x9c000 0xa0000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_40 : walkT check 0xa0000 0xa4000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_41 : walkT check 0xa4000 0xa8000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_42 : walkT check 0xa8000 0xac000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_43 : walkT check 0xac000 0xb0000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_44 : walkT check 0xb0000 0xb4000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_45 : walkT check 0xb4000 0xb8000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_46 : walkT check 0xb8000 0xbc000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_47 : walkT check 0xbc000 0xc0000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_48 : walkT check 0xc0000 0xc4000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_49 : walkT check 0xc4000 0xc8000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_50 : walkT check 0xc8000 0xcc000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_51 : walkT check 0xcc000 0xd0000 17 origTree 0 0 = true := by
  decide +kernel
private theorem walk_52 : walkT check 0xd0000 0xd2210 17 origTree 0 0 = true := by
  decide +kernel
end

private theorem walks (x : Nat) (hx : x < 0xd2210) : ∃ lo hi, lo ≤ x ∧ x < hi ∧
    walkT check lo hi 17 origTree 0 0 = true := by
  by_cases h0 : x < 0x4000
  · exact ⟨_, _, (by omega : 0x0 ≤ x), h0, walk_0⟩
  by_cases h1 : x < 0x8000
  · exact ⟨_, _, (by omega : 0x4000 ≤ x), h1, walk_1⟩
  by_cases h2 : x < 0xc000
  · exact ⟨_, _, (by omega : 0x8000 ≤ x), h2, walk_2⟩
  by_cases h3 : x < 0x10000
  · exact ⟨_, _, (by omega : 0xc000 ≤ x), h3, walk_3⟩
  by_cases h4 : x < 0x14000
  · exact ⟨_, _, (by omega : 0x10000 ≤ x), h4, walk_4⟩
  by_cases h5 : x < 0x18000
  · exact ⟨_, _, (by omega : 0x14000 ≤ x), h5, walk_5⟩
  by_cases h6 : x < 0x1c000
  · exact ⟨_, _, (by omega : 0x18000 ≤ x), h6, walk_6⟩
  by_cases h7 : x < 0x20000
  · exact ⟨_, _, (by omega : 0x1c000 ≤ x), h7, walk_7⟩
  by_cases h8 : x < 0x24000
  · exact ⟨_, _, (by omega : 0x20000 ≤ x), h8, walk_8⟩
  by_cases h9 : x < 0x28000
  · exact ⟨_, _, (by omega : 0x24000 ≤ x), h9, walk_9⟩
  by_cases h10 : x < 0x2c000
  · exact ⟨_, _, (by omega : 0x28000 ≤ x), h10, walk_10⟩
  by_cases h11 : x < 0x30000
  · exact ⟨_, _, (by omega : 0x2c000 ≤ x), h11, walk_11⟩
  by_cases h12 : x < 0x34000
  · exact ⟨_, _, (by omega : 0x30000 ≤ x), h12, walk_12⟩
  by_cases h13 : x < 0x38000
  · exact ⟨_, _, (by omega : 0x34000 ≤ x), h13, walk_13⟩
  by_cases h14 : x < 0x3c000
  · exact ⟨_, _, (by omega : 0x38000 ≤ x), h14, walk_14⟩
  by_cases h15 : x < 0x40000
  · exact ⟨_, _, (by omega : 0x3c000 ≤ x), h15, walk_15⟩
  by_cases h16 : x < 0x44000
  · exact ⟨_, _, (by omega : 0x40000 ≤ x), h16, walk_16⟩
  by_cases h17 : x < 0x48000
  · exact ⟨_, _, (by omega : 0x44000 ≤ x), h17, walk_17⟩
  by_cases h18 : x < 0x4c000
  · exact ⟨_, _, (by omega : 0x48000 ≤ x), h18, walk_18⟩
  by_cases h19 : x < 0x50000
  · exact ⟨_, _, (by omega : 0x4c000 ≤ x), h19, walk_19⟩
  by_cases h20 : x < 0x54000
  · exact ⟨_, _, (by omega : 0x50000 ≤ x), h20, walk_20⟩
  by_cases h21 : x < 0x58000
  · exact ⟨_, _, (by omega : 0x54000 ≤ x), h21, walk_21⟩
  by_cases h22 : x < 0x5c000
  · exact ⟨_, _, (by omega : 0x58000 ≤ x), h22, walk_22⟩
  by_cases h23 : x < 0x60000
  · exact ⟨_, _, (by omega : 0x5c000 ≤ x), h23, walk_23⟩
  by_cases h24 : x < 0x64000
  · exact ⟨_, _, (by omega : 0x60000 ≤ x), h24, walk_24⟩
  by_cases h25 : x < 0x68000
  · exact ⟨_, _, (by omega : 0x64000 ≤ x), h25, walk_25⟩
  by_cases h26 : x < 0x6c000
  · exact ⟨_, _, (by omega : 0x68000 ≤ x), h26, walk_26⟩
  by_cases h27 : x < 0x70000
  · exact ⟨_, _, (by omega : 0x6c000 ≤ x), h27, walk_27⟩
  by_cases h28 : x < 0x74000
  · exact ⟨_, _, (by omega : 0x70000 ≤ x), h28, walk_28⟩
  by_cases h29 : x < 0x78000
  · exact ⟨_, _, (by omega : 0x74000 ≤ x), h29, walk_29⟩
  by_cases h30 : x < 0x7c000
  · exact ⟨_, _, (by omega : 0x78000 ≤ x), h30, walk_30⟩
  by_cases h31 : x < 0x80000
  · exact ⟨_, _, (by omega : 0x7c000 ≤ x), h31, walk_31⟩
  by_cases h32 : x < 0x84000
  · exact ⟨_, _, (by omega : 0x80000 ≤ x), h32, walk_32⟩
  by_cases h33 : x < 0x88000
  · exact ⟨_, _, (by omega : 0x84000 ≤ x), h33, walk_33⟩
  by_cases h34 : x < 0x8c000
  · exact ⟨_, _, (by omega : 0x88000 ≤ x), h34, walk_34⟩
  by_cases h35 : x < 0x90000
  · exact ⟨_, _, (by omega : 0x8c000 ≤ x), h35, walk_35⟩
  by_cases h36 : x < 0x94000
  · exact ⟨_, _, (by omega : 0x90000 ≤ x), h36, walk_36⟩
  by_cases h37 : x < 0x98000
  · exact ⟨_, _, (by omega : 0x94000 ≤ x), h37, walk_37⟩
  by_cases h38 : x < 0x9c000
  · exact ⟨_, _, (by omega : 0x98000 ≤ x), h38, walk_38⟩
  by_cases h39 : x < 0xa0000
  · exact ⟨_, _, (by omega : 0x9c000 ≤ x), h39, walk_39⟩
  by_cases h40 : x < 0xa4000
  · exact ⟨_, _, (by omega : 0xa0000 ≤ x), h40, walk_40⟩
  by_cases h41 : x < 0xa8000
  · exact ⟨_, _, (by omega : 0xa4000 ≤ x), h41, walk_41⟩
  by_cases h42 : x < 0xac000
  · exact ⟨_, _, (by omega : 0xa8000 ≤ x), h42, walk_42⟩
  by_cases h43 : x < 0xb0000
  · exact ⟨_, _, (by omega : 0xac000 ≤ x), h43, walk_43⟩
  by_cases h44 : x < 0xb4000
  · exact ⟨_, _, (by omega : 0xb0000 ≤ x), h44, walk_44⟩
  by_cases h45 : x < 0xb8000
  · exact ⟨_, _, (by omega : 0xb4000 ≤ x), h45, walk_45⟩
  by_cases h46 : x < 0xbc000
  · exact ⟨_, _, (by omega : 0xb8000 ≤ x), h46, walk_46⟩
  by_cases h47 : x < 0xc0000
  · exact ⟨_, _, (by omega : 0xbc000 ≤ x), h47, walk_47⟩
  by_cases h48 : x < 0xc4000
  · exact ⟨_, _, (by omega : 0xc0000 ≤ x), h48, walk_48⟩
  by_cases h49 : x < 0xc8000
  · exact ⟨_, _, (by omega : 0xc4000 ≤ x), h49, walk_49⟩
  by_cases h50 : x < 0xcc000
  · exact ⟨_, _, (by omega : 0xc8000 ≤ x), h50, walk_50⟩
  by_cases h51 : x < 0xd0000
  · exact ⟨_, _, (by omega : 0xcc000 ≤ x), h51, walk_51⟩
  exact ⟨_, _, (by omega : 0xd0000 ≤ x), hx, walk_52⟩

/-- Every selected word beginning anywhere in the file-backed LOAD prefix is listed. -/
theorem complete {offset value : Nat} (hx : offset < 0xd2210)
    (hvalue : le32At 17 origTree offset = some value) (htarget : target value = true) :
    (offset, value) ∈ fileMatches := by
  obtain ⟨lo, hi, hlo, hhi, hwalk⟩ := walks offset hx
  exact fileTargets_of_walk target_high hwalk hlo hhi (by omega) hvalue htarget

/-- The header parser identifies these LOAD segments from the original ELF. Each file-backed
word in a LOAD segment lies in the scanned prefix. -/
theorem complete_load {segment : Segment} {relative value : Nat}
    (hseg : segment ∈ Person.Program.Original.elfL.segments) (hrel : relative + 4 ≤ segment.fileSize)
    (hvalue : le32At 17 origTree (segment.fileOffset + relative) = some value)
    (htarget : target value = true) : (segment.fileOffset + relative, value) ∈ fileMatches := by
  apply complete _ hvalue htarget
  change segment ∈ segs at hseg
  simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hseg
  rcases hseg with rfl | rfl | rfl | rfl <;> dsimp at * <;> omega

end Person.Program.Replacement.OneShot.FileTargets

#print axioms Person.Program.Replacement.OneShot.FileTargets.complete_load
