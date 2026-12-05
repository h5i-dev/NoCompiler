import NoCompiler.Armv7em.Machine

/-!
Regressions found by the differential test against qemu-arm `-cpu cortex-m4`/`cortex-m7`
(`crates/nocompiler-typed/tests/armv7em_semantics.rs`).

1. `MOVS.W Rd, Rm` (T3) inside an IT block sets N, Z and C. Only the 16-bit `MOVS Rd, Rm` (T2)
   is affected by an IT block, and it is UNPREDICTABLE there (`itIllegal`). The model used to
   drop the flag update of every `movReg` inside an IT block.
2. Instructions outside the model decode to nothing, so no step exists from them and nothing is
   proved about a program that reaches them (the hardware runs them; the encodings are clang's,
   run under qemu): RRX, TEQ, ADC/SBC with an immediate. A one-register LDM/STM (T2) is
   UNPREDICTABLE and is refused too.
-/
namespace TypedTests.Armv7emModelRegressions
open NoCompiler NoCompiler.Armv7em

/-- In an IT block (`ITE HI`, second slot: `LS`) with C = 0, so `LS` holds. -/
def inIT : State :=
  { regs := fun r => if r.val = 12 then 0x7fff#32 else 0, pc := 0x8000000#32,
    flagN := true, flagZ := false, flagC := false, flagV := false, flagQ := false,
    itState := 0x98#8, mem := fun _ => 0 }

/-- `movsls.w r3, r12` (`ea5f 030c`) decodes to a flag-setting `movReg`. -/
theorem movs_w_decodes :
    decodeWide 0xea5f#16 0x030c#16 = some (.movReg Reg4.r3 Reg4.r12 true 4) := by decide +kernel

/-- …and sets N from `r12 = 0x7fff` inside the IT block, as the processor does. -/
theorem movs_w_in_it_sets_flags :
    ((exec Profile.base (.movReg Reg4.r3 Reg4.r12 true 4) inIT).map fun s =>
      (s.reg Reg4.r3, s.flagN, s.flagZ, s.itState)) = some (0x7fff#32, false, false, 0#8) := by
  decide +kernel

/-- `rrxs r12, r7` -/
theorem rrx_none : decodeWide 0xea5f#16 0x0c37#16 = none := by decide +kernel
/-- `sbcs.w r1, r5, r1, rrx` -/
theorem sbc_rrx_none : decodeWide 0xeb75#16 0x0131#16 = none := by decide +kernel
/-- `teq.w r5, #0x2d2d2d2d` -/
theorem teq_imm_none : decodeWide 0xf095#16 0x3f2d#16 = none := by decide +kernel
/-- `teq.w r4, r2, ror #8` -/
theorem teq_reg_none : decodeWide 0xea94#16 0x2f32#16 = none := by decide +kernel
/-- `adcs r0, r4, #0xebebebeb` -/
theorem adc_imm_none : decodeWide 0xf154#16 0x30eb#16 = none := by decide +kernel
/-- `ldm.w r10, {r4}` (UNPREDICTABLE) -/
theorem ldm_one_none : decodeWide 0xe89a#16 0x0010#16 = none := by decide +kernel
/-- `stm.w r10!, {r7}` (UNPREDICTABLE) -/
theorem stm_one_none : decodeWide 0xe8aa#16 0x0080#16 = none := by decide +kernel

end TypedTests.Armv7emModelRegressions
