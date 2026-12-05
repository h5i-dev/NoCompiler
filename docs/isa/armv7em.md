# ARMv7E-M / Thumb-2 (Cortex-M4/M7): experimental

The Thumb-2 back end is **experimental**. Its results are Lean proofs only; it is not on
par with RV64 and AArch64.

| | Status |
|---|---|
| Machine model (`lean/isa/armv7em`, `lean/NoCompiler/Armv7em`) | integer + DSP subset, below |
| Typed checker and its soundness (`Armv7em.Fn.check_sound`, `Prog.check_sound`, `Fn.check_sound_hw`) | Lean, proved |
| Relational checker (`Armv7em.Rel.check_sound`, on the shared `Rel.Gen`) | Lean, proved |
| `safe prove` / `safe verify` CLI integration | not supported |
| Rust typed checker (`nocompiler-typed`) | not supported |
| Compilation from C/C++ or Rust | not supported |
| Floating point (FPU, `vfp`/`fpv5`) | not supported: decodes to `fpUnsupported`, no step |

What is proved is stated over `Armv7em.Step prof c P` (fetch from the code image, decode,
permission check, `exec`) for `Profile.base` (ARMv7-M) or `Profile.withDsp` (ARMv7E-M).
Cortex-M4 and Cortex-M7 share the model. `TypedTests/Armv7emSoundnessAudit.lean` checks that
these theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.

## The model against the processor

`crates/nocompiler-typed/tests/armv7em_semantics.rs` runs random Thumb-2 programs (64 by
default, `NOCOMPILER_ARMV7EM_SEM_PROGRAMS`) under `qemu-arm -cpu cortex-m4` and
`-cpu cortex-m7`, and under `Armv7em.exec` in Lean, and compares the scratch buffer, r0–r12,
sp, lr, the stack area and APSR's N Z C V Q bits. Operands are biased to 0, ±1, the signed
and unsigned extremes and halfword pairs. The programs cover 16- and 32-bit encodings,
flag-setting forms, every immediate shift, register shifts, modified immediates, IT blocks
(with flag-setting 16-bit forms in them, which then do not set flags), conditional branches,
`cbz`/`cbnz`, multiplies and long multiplies, divides (`INT_MIN / -1` included), bit-field,
saturate, extend, reverse and count instructions, the DSP instructions the model has
(`smulxy`, `smlaxy`, `smuad[x]`, `smlad[x]`, `qadd`, `qsub`, `qdadd`, `qdsub`,
`sadd16`/`ssub16`/`uadd16`/`usub16`), loads and stores of every width in offset, register,
pre- and post-indexed modes, `ldrd`/`strd`, `ldm`/`stm`, `push`/`pop`, literal-pool loads
and `adr`. It needs qemu ≥ 8 (7.2's user mode cannot run M-profile CPUs).

It found one disagreement, fixed with regression theorems in
`TypedTests/Armv7emModelRegressions.lean`: `MOVS.W Rd, Rm` inside an IT block sets the
flags on the processor, and the model (and, copying it, the typed checker's and the
relational checker's symbolic steps) left them unchanged.

An independent audit of the model (`docs/audit/thumb2-isa.md` on the `audit/thumb2-isa`
branch: a spec review, an exhaustive 16-bit and sampled 32-bit decoder comparison with
`llvm-objdump`, and 1,041 qemu tests) found the same bug (C1) and four more, fixed with
regression theorems in the same file:

- C2: SP bits [1:0] are always 0 (B1.4.1), and the processor clears them on a write. The
  model refuses such a write instead (no step; `spWriteGuard`), and the typed checker accepts
  a write to SP only of a value its solver shows to be a multiple of 4 (`Fn.spGuard`).
- C3: `B<c>` (T1, T3) anywhere in an IT block is UNPREDICTABLE; it was accepted in the last
  slot when the condition failed.
- C4: `ThumbExpandImm` with `imm12<11:10> = 00`, `imm12<9:8> ≠ 00` and `imm12<7:0> = 0` is
  UNPREDICTABLE; it decoded (13 instructions).
- C5: the 16-bit `ADD (register)` with `Rd = PC` (`ADD PC, PC` is UNPREDICTABLE, `ADD PC, Rm`
  is not in the model) decoded, and was skipped in a false IT slot whatever its position.

## Not in the model

These have no step. The typed theorems (`Meets`) prove that a checked program never
reaches one. The relational theorems are partial equivalences: they say nothing about an
input on which either run reaches one (or does not finish), while the processor would go on.

- RRX (as an instruction and as a shifted operand), TEQ, ADC/SBC with an immediate;
- the DSP instructions not listed above (`sel`, `ssat16`, `smlald`, `smmul`, `uqadd8`, …);
  the model has no APSR.GE state, so `sadd16` and its kin do not record GE;
- division by zero (the processor returns 0 when `CCR.DIV_0_TRP` is clear);
- unaligned loads and stores (allowed by the processor for `ldr`/`str` words and halfwords);
- one-register `ldm`/`stm` (T2) and other UNPREDICTABLE encodings;
- floating point, system instructions (`mrs`, `msr`, `cps`, `svc`, barriers, …), exceptions
  and `EXC_RETURN`;
- a write to SP of a value with bits [1:0] set (the processor clears them; audit C2);
- `MOV PC, Rm` to an odd address (the processor clears bit 0; audit M1); `ADD PC, Rm`,
  `MOV.W SP, Rm`, `ADD`/`SUB` with `Rn = SP` and a register, `LDRD`/`STRD` with SP writeback,
  `LDRD` (literal), `LDMDB`/`STMDB` (audit M4).

Also from the audit, not fixed: `condHolds 0xF` is false where ConditionPassed is true (N1;
unreachable, IT and `B<c>` refuse that condition); APSR.GE is not modeled (N2; unobservable
while `SEL` and `MRS` are refused).

## 32-bit values in the shared 64-bit checker

`Rel.Gen` works on 64-bit words. The ARMv7E-M instance (`Armv7em.Rel.mach`) embeds
registers, PCs and addresses with `zeroExtend 64` and the 32-bit memory as zero above
`2^32` (`embedMem`); every register value and address the symbolic step computes is masked
back to 32 bits (`zx32T`), and loads and stores are aligned, so no access straddles `2^32`.
`Armv7em.Rel.check_sound` states the result back in 32 bits. Its entry condition
(`RelEntry.spNoWrap`) asks that the compared-out stack zone not wrap below address 0.
Targeted tests of the wrap (pairs equal only modulo `2^32` accepted, pairs a 64-bit or
unbounded reading would accept but the processor tells apart rejected) are not yet part of
the build.

Examples on linked Cortex-M4/M7 images: [`docs/typed/relational.md`](../typed/relational.md)
(ARMv7E-M Thumb-2 section).
