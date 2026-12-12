import Person.Fast.RightRepackArgs
import Person.Conv.FastPath.Prelude.Heads
open NoCompiler.ISA.RV64

namespace Person.Fast.RightCellReplay.NextPair

open NoCompiler NoCompiler.Rel
open Person.Conv.FastPath.Prelude.InitialMap (MapEntry Prefix)

/-- The repeated pair uses the same map invariant and whole-pack proof as
the first pair. This bridge has no pair-zero condition. -/
theorem repeated_map_entry {s t : State} (args : PackArguments s t)
    (depthSlot : loadVal .ld s.mem (s.reg 2 + 24#64) = s.reg 26)
    (positive : (0 : Word) < s.reg 26) (bound : s.reg 26 ≤ 256)
    (stack : s.reg 2 < 0x1000000000000000)
    (side : (loadVal .ld s.mem (s.reg 2 + 72#64) +
      loadVal .ld s.mem (s.reg 2 + 56#64)) + 2#64 * s.reg 26 ≤ s.reg 2 ∨
      s.reg 2 + 2384 ≤ loadVal .ld s.mem (s.reg 2 + 72#64) + loadVal .ld s.mem (s.reg 2 + 56#64))
    (noWrap : loadVal .ld s.mem (s.reg 2 + 72#64) +
      loadVal .ld s.mem (s.reg 2 + 56#64) ≤
      (loadVal .ld s.mem (s.reg 2 + 72#64) +
        loadVal .ld s.mem (s.reg 2 + 56#64)) + 2#64 * s.reg 26 - 1)
    (ra : aligned (s.reg 1) 4) : ∃ ρ, MapEntry ρ t := by
  refine Person.Conv.FastPath.Prelude.Heads.map_entry_at_pack_head args.pc args.live ?_ ?_ args.filterArg
    ?_ ?_ ?_ ?_ ?_ ?_
  · change t.reg 10 = t.reg 2 + 136#64
    rw [args.buffer, args.stack]
  · rw [args.count, args.depth, depthSlot]
  · rw [args.depth]; exact positive
  · rw [args.depth]; exact bound
  · rw [args.stack]; exact stack
  · rw [args.filterBase, args.depth, args.stack]
    exact side
  · rw [args.filterBase, args.depth]
    exact noWrap
  · rw [args.link]; exact ra

/-- On a repeated pair combine the ordinary map summary and the common
post-pack suffix. The packed contents and the write frame refer to the
actual incoming pack state. -/
theorem repack_to_pixel {ρ : Env} {t : State} (entry : MapEntry ρ t)
    (height : Person.Conv.FastPath.Prelude.InitialMap.HasHeight (t.reg 2) t.mem) (ra : aligned (t.reg 1) 4) :
    Prefix t (Person.Conv.FastPath.Prelude.InitialMap.RepackedHead ρ t) := by
  intro n finish run
  obtain ⟨u, m, ⟨resume, frame⟩, mapSteps, mapShorter, rest⟩ :=
    Person.Conv.FastPath.Prelude.InitialMap.wholePack ρ entry run
  obtain ⟨v, l, cut, suffixSteps, suffixShorter, tail⟩ :=
    Person.Conv.FastPath.Prelude.InitialMap.suffixAfterPack height ra resume frame rest
  exact ⟨v, l, cut, mapSteps.trans suffixSteps,
    Nat.lt_of_lt_of_le suffixShorter mapShorter, tail⟩

private theorem pack_height {s t : State} (args : PackArguments s t)
    (height : Person.Conv.FastPath.Prelude.InitialMap.HasHeight (s.reg 2) s.mem) :
    Person.Conv.FastPath.Prelude.InitialMap.HasHeight (t.reg 2) t.mem := by
  have same : loadVal .ld t.mem (t.reg 2 + 64#64) =
      loadVal .ld s.mem (s.reg 2 + 64#64) := by
    rw [args.stack, args.memory]
    apply NoCompiler.Rel.loadVal_congr .ld
    apply Machine.readLE_congr
    intro i hi
    change i < 8 at hi
    have small : (BitVec.ofNat 64 i).toNat < 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact hi
    rw [Machine.writeLE_other, Machine.writeLE_other]
    · change 8 ≤ (s.reg 2 + 64#64 + BitVec.ofNat 64 i - (s.reg 2 + 80#64)).toNat
      bv_omega
    · change 8 ≤ (s.reg 2 + 64#64 + BitVec.ofNat 64 i - (s.reg 2 + 88#64)).toNat
      bv_omega
  intro zero
  apply height
  exact same.symm.trans zero

/-- Execute the actual edge into the next pack loop and then the complete
map and suffix, all along the same counted candidate run. -/
theorem repack_next_visit {s : State} (pc : s.pc = 0x10e3b4) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) (signedDepth : (0#64).slt (s.reg 26) = true)
    (more : pairRemains s = true)
    (depthSlot : loadVal .ld s.mem (s.reg 2 + 24#64) = s.reg 26)
    (positive : (0 : Word) < s.reg 26) (bound : s.reg 26 ≤ 256)
    (stack : s.reg 2 < 0x1000000000000000)
    (side : (loadVal .ld s.mem (s.reg 2 + 72#64) +
      loadVal .ld s.mem (s.reg 2 + 56#64)) + 2#64 * s.reg 26 ≤ s.reg 2 ∨
      s.reg 2 + 2384 ≤ loadVal .ld s.mem (s.reg 2 + 72#64) + loadVal .ld s.mem (s.reg 2 + 56#64))
    (noWrap : loadVal .ld s.mem (s.reg 2 + 72#64) +
      loadVal .ld s.mem (s.reg 2 + 56#64) ≤
      (loadVal .ld s.mem (s.reg 2 + 72#64) +
        loadVal .ld s.mem (s.reg 2 + 56#64)) + 2#64 * s.reg 26 - 1)
    (height : Person.Conv.FastPath.Prelude.InitialMap.HasHeight (s.reg 2) s.mem) :
    Prefix s (fun v => ∃ t ρ, PackArguments s t ∧ MapEntry ρ t ∧
      Person.Conv.FastPath.Prelude.InitialMap.RepackedHead ρ t v) := by
  intro n finish run
  obtain ⟨t, m, args, steps, less, tail⟩ := pack_arguments pc live ra signedDepth more run
  obtain ⟨ρ, entry⟩ := repeated_map_entry args depthSlot positive bound stack side noWrap ra
  have ra' : aligned (t.reg 1) 4 := args.link.symm ▸ ra
  obtain ⟨v, l, head, pack, shorter, rest⟩ := repack_to_pixel entry (pack_height args height) ra' tail
  exact ⟨v, l, ⟨t, ρ, args, entry, head⟩, steps.trans pack, Nat.lt_trans shorter less, rest⟩

end Person.Fast.RightCellReplay.NextPair
