import RelTests.WalkElfToy.Conn0
/-!
# Kernel rejections of the walker (review-pr82, "Negative and positive tests")

The ELF zone toy's one-time proof (`RelTests.WalkElfToy`: segments `seg0` = main, `seg1` = f, table
`T`) against changed binaries (`deployment-fixtures/walk-neg-rv64.S`, `build-walk-neg.sh`). Each
`example` is a kernel evaluation of the Bool check the proof needs, to `false`: the old proof
cannot be reused. The same cases are rejected by the checkers that would build a new proof
(`crates/nocompiler-rel/tests/walk-neg.sh`: walk-gen's table inference, the type checker, the
relational checker).
-/
namespace RelTests.WalkNeg
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.Walk RelTests.WalkElfToy

def cchgBytes : ByteArray := deployment_elf "walk-neg-cchg.elf"
def shiftBytes : ByteArray := deployment_elf "walk-neg-shift.elf"
/-- The candidate (f′) with one instruction of main changed (`li a7, 94`). -/
def cchg : Elf := (parseElf 243 cchgBytes).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩
/-- Another binary: the original with a `nop` before main (the same code one word higher). -/
def shift : Elf := (parseElf 243 shiftBytes).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩

theorem cchg_parses : (parseElf 243 cchgBytes).isSome = true := by decide +kernel
theorem shift_parses : (parseElf 243 shiftBytes).isSome = true := by decide +kernel

/-! ## A changed ELF does not reuse the old proof -/

/-- One changed instruction in the unchanged code: the old `main` segment is not what it loads
    (`Conn0.c0` is the same check, `true`, for the real candidate)… -/
example : codeCheck cchg seg0.code = false := by decide +kernel
/-- …while the changed function is (only `C` differs). -/
example : codeCheck cchg RelTests.WalkZoneToy.Cand.seg'.code = true := by decide +kernel

/-! ## An unchanged-code proof is not valid for another binary -/

example : codeCheck shift seg0.code = false := by decide +kernel
example : codeCheck shift seg1.code = false := by decide +kernel

/-! ## The old table does not pass changed unchanged code
`0x1110c` is the return site of main's first call (`mv a1, a0` in the toy). -/

/-- `add a1, a0, t1`: reads t1, a caller-saved register the call may change (not in `Eret`). -/
example : rowCore T 0x1110c#64 0x006505b3#32 = false := by decide +kernel
/-- `ld a1, -8(sp)`: reads a byte of the zone the call may leave different. -/
example : rowZ T 0x1110c#64 0xff813583#32 = false := by decide +kernel
/-- The toy's row itself passes both. -/
example : (rowCore T 0x1110c#64 0x00050593#32 && rowZ T 0x1110c#64 0x00050593#32) = true := by
  decide +kernel
/-- `jr a0`: an indirect jump with no proven targets; the segment check behind the walker's
    `indirect` premise (`noJalr_of_segs`) fails. -/
example : noJalrSeg { seg0 with words := seg0.words.set! 2 0x00050067#32 } = false := by decide +kernel

end RelTests.WalkNeg
