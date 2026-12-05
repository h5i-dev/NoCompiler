# Plan: Info-ZIP unzip crc32 with the AArch64 CRC32 instructions

An independent reproduction, with NoCompiler, of the unzip result in Tacit Research's
[post](https://tacitresearch.com/blog/proved-faster-machine-code/) (2026-12-04). They report
"unzip (C)", one function replaced, 1.61x whole-program speedup on Graviton4. The function is a
byte-at-a-time table-driven CRC loop (43 instructions per 8 bytes) rewritten with `crc32x`
(5 instructions per 8 bytes). The table lies in writable memory, so the rewrite checks the 256
entries at run time before using the instruction. Their exact build, inputs and loader are not
public. This is a reproduction of the idea, not of their numbers.

## Performance is modeled, not measured

No AArch64 hardware is used. All speed numbers come from LLVM 23.1.6 `llvm-mca`, the same as
the other optimization benchmarks ([tflm](../tflm/measure.py),
[docs/blog/ai-optimize-beyond-o3.md](../../../docs/blog/ai-optimize-beyond-o3.md)):

- The main model is `-mcpu=neoverse-v2` (the Graviton4 core). The comparison model is
  `-mcpu=neoverse-n1` (Graviton2).
- Function level: modeled cycles per 8 bytes of the steady-state crc32 loop, before and after.
- Whole program ([profile.py](profile.py)):
  - `unzip` extracts each test archive under `qemu-aarch64`. `-d in_asm,exec,nochain` logs every
    executed translation block.
  - The log gives dynamic instruction counts per function. Each distinct block also gets an
    `llvm-mca` steady-state cycle count, which is multiplied by its execution count.
  - The crc32 share of modeled cycles, and the ratio of modeled total cycles between the
    original and rewritten binaries, give the estimated whole-program speedup.
- The model leaves out cache misses, branch mispredictions, the kernel and I/O. QEMU stands in
  for perf. QEMU has no `neoverse-v2` CPU, so the V2 run uses `-cpu neoverse-n2`, the same Armv9
  and SVE2 generation; this choice decides which glibc routines (SVE memcpy and so on) run. The
  result is an estimate from a model, and the report says so. There is no real-hardware script.

## What exists today (checked 2026-12-05)

| Piece | State |
| --- | --- |
| unzip 6.0 source, AArch64 build | **done** here: [fetch.sh](fetch.sh) gets Debian 6.0-28 and a bookworm arm64 glibc sysroot (8 MB); [build.sh](build.sh) builds with clang 23, `generic` (-O2) and `v2` (-O3 -mcpu=neoverse-v2). No aarch64 GCC on this host, so GCC builds are not covered. |
| Hot function | **crc32 in crc32.c.** Both builds emit the loop Tacit shows: 8 x (`ldrb`, `eor`, `and`, `ldr`, `eor`) + 3 = 43 instructions per 8 bytes (45 with clang's loop control), plus a byte loop for the tail. |
| CRC table | **Not a const array in unzip.** `unzpriv.h:100` defines `DYNAMIC_CRC_TABLE` for every non-FUNZIP build, and with it `DYNALLOC_CRCTAB`. `get_crc_table()` mallocs 256 `ulg` (8-byte) entries and fills them on the first call (`make_crc_table`, polynomial 0xEDB88320). `free_crc_table()` (from `free_G_buffers`) frees them. crc32 calls `get_crc_table()` on every call. |
| Correctness harness | **done**: [check.sh](check.sh) (unzip `-t` and `-p` under QEMU against Python zipfile, 5 archives from [mkinputs.py](mkinputs.py)), and [crc_test.sh](crc_test.sh) (the compiled crc32 against a replacement: lengths 0..4100, 16 offsets, 64-bit crc arguments, NULL buffer; a wrong polynomial is caught). |
| Rewrite | **done (unproved)**: [asm/crc32_x.s](asm/crc32_x.s) has the same frame and the same `get_crc_table` call, then `crc32x` per 8 bytes and `crc32b` per byte. It passes check.sh and crc_test.sh. `CRC32_ASM=... build.sh` relinks it. |
| Checked rewrite | **done**: [asm/crc32_x_checked.s](asm/crc32_x_checked.s) checks `low32(tab[i]) == crc32b(i, 0)` for the 256 entries when it sees a table address it has not checked, records the address (flag), else runs the C's table loop. Passes check.sh (generic, v2) and crc_test.sh, including a corrupted-table pass (0 mismatches; the unchecked rewrite: 5909 of 9616). Proved (`meets_crc32`, 41 s). Modeled cost: about 600 cycles once per table (the 256 checks), 4 instructions per call; whole-program modeled speedup equal to the unchecked rewrite to 3 digits (V2: 1.71x to 2.41x, N1: 1.44x to 1.73x over the 4 archives). |
| Decoder (Rust) | `crc32{b,h,w,x}` and `crc32c*` decode (`nocompiler-arch/src/aarch64/mod.rs:1901`). |
| Lean ISA | Upstream (vendored, unmodified) already has `Instr.crc32` and `evalCrc32` (via `poly32Mod2`, ASL-faithful, `Eval.lean:769-787, 2875`) and decodes it. |
| Lean profile and typed checker | **done** (branch bench/unzip-crc32-b): `access .crc32 = .pure`, `dpDest .crc32 ↦ (rd, false)`, Rust `DP` table; the dpDest proofs needed no change. QEMU differential test `tests/a64_crc32.rs` (512 cases, mutants caught), decode and typed corpus. `asm/crc32_x.s` is checked and proved (`meets_crc32`, total, standard axioms, 8.5 s). |
| Relational checker | **Cannot do this pair.** It is stuck on crc32 (`A64/Rel/Exec.lean:766`). Its loop inference proposes 1:1, 2:1 or 1:2 cut ratios only, and an unrolled loop with a remainder loop is listed as unsupported (`docs/typed/relational.md:100,182`). It has no theorem for table contents (LinkedData is RV64-only and shows only that equal bytes load equal). The table-to-polynomial link is outside its linear normalizer. |
| Whole-binary binding | **Missing for AArch64.** `nocompiler verify` replacement is RV64-only (`nocompiler-rel/src/prove.rs:2597`). Deployment requires static ET_EXEC (`Deployment/ELF.lean:105`), and unzip is dynamic. `safe image-proof` binds an address range of an ELF. |
| In-place patch | **done**: [patch.py](patch.py) writes the rewrite over crc32 in the original ELF (udf padding, `bl get_crc_table` resolved at that address); only bytes inside crc32 differ (245 generic, 336 v2); the patched binaries pass check.sh. The checked rewrite has a .bss flag, so it cannot be patched in place. [bind.sh](bind.sh) binds the proof to the patched image (`crc32_in_unzip`: the signature in every `Code` that holds the patched words, without writing the image as a term); its Lean check was OOM-killed at the 8 GB cap and is not established yet. |

## The proof

The goal is the same contract as Tacit's: the original and the rewrite give the same
caller-visible result. It is obtained here by proving both functions against one functional
specification, plus memory safety from the typed checker.

1. **Generic CRC lemma** (new module, outside `A64/*`, reusable for ICU and others).
   - `crcByte c b = step^8 (c ^^^ b)`, where `step c = if c.lsb then (c >>> 1) ^^^ 0xEDB88320
     else c >>> 1`. The 256-entry table is `tab n = step^8 n` (`decide`: these are exactly the
     values `make_crc_table` computes).
   - Table form: `tab ((c ^^^ b) &&& 0xff) ^^^ (c >>> 8) = crcByte c b`.
   - Instruction form: `evalCrc32 false .B c b = crcByte c b`, and `evalCrc32 false .X c x` is
     eight `crcByte` steps over the little-endian bytes of `x`.
   - The repo's axiom audit rules out `bv_decide` (its proofs add `Lean.ofReduceBool`), so these
     are kernel proofs. Every map involved is GF(2)-linear (`poly32Mod2`, `reverseBits`, shifts,
     xor). First prove linearity once (induction over the `poly32Mod2` loop). Then check the
     equalities on the 40 or 96 basis vectors by kernel evaluation.
   - About 400 to 700 lines.
2. **A64 profile for CRC32** (small edits to existing files, each logged in
   `~/Dev/agents/m5-coord.md`).
   - `access` gets `.crc32` as `.pure`.
   - `dpDest` gets `.crc32 _ _ rd _ _ ↦ (rd, false)`.
   - Update the proofs that case on `dpDest` (`Sound/Rules.lean`, `Step.lean`, `Succs.lean`).
   - The Rust `DP` table gets `crc32*` (havoc rd).
   - Under 100 lines. The typed checker then proves memory safety of `crc32_x.s`: it reads
     `buf[0..len)` only and keeps the frame.
3. **Tests for the new instruction support.**
   - Extend the A64 QEMU differential test: `a64exec` runs `crc32{b,h,w,x}` and `crc32c*` on
     random registers against `qemu-aarch64-static`, with a mutant (wrong polynomial) that must
     disagree.
   - Add `crc32*` words to the decode corpus.
   - Add the new lemmas to the axiom audit.
4. **Functional proofs of both crc32 bodies** (the main work; about 1,000 to 1,500 lines).
   - The spec, under the precondition `TableOk t`: for i < 256, the 64-bit word at `t + 8i`
     equals `tab i`.
   - The original's result is `~(fold crcByte (~crc) buf[0..len))`.
   - Loop invariants: 8-byte loop and tail loop, for the compiled original (table form) and for
     the rewrite (instruction form).
   - Built on the A64 machine semantics (`A64.Step`, `exec_of_loop`-style rules), proved
     directly in Lean because the relational checker cannot match 8:1 with a remainder loop.
   - Equivalence follows as a corollary: same spec, same call to `get_crc_table`, same frame.
   - The rewrite needs neither `TableOk` nor the table, so its proof is unconditional.
5. **Where `TableOk` comes from.** This is the difference from Tacit. Three options, in order of
   effort:
   - (a) **Run-time check, like Tacit.** A variant checks the table on its first use (256
     compares, then a flag), so equivalence holds without a precondition. Small; gives the same
     guarantee as theirs.
   - (b) **Static, from `get_crc_table`.** Prove the postcondition `TableOk result` for
     `get_crc_table` and `make_crc_table` (the bit loop computes `tab`; one lemma). Then show no
     other code writes the 2 KiB block between allocation and `free_crc_table`. That second part
     is a whole-program frame property. With NoCompiler it reduces to memory safety (typed
     checks) of every function that runs, libc included, so a full proof is large. A stated
     assumption ("the rest of unzip is memory-safe") is honest but weaker than (a).
   - (c) **Static table.** Rebuild with a const table in `.rodata`, where `TableOk` follows from
     the ELF bytes and read-only mapping. This changes the original binary, so it no longer
     matches "same build".
   - Proposal: do (a) as the headline (equal guarantee, plus memory safety). Report (b) as the
     reason a static proof needs a whole-program frame argument, with the precise assumption.
6. **Binding.** The rewrite (29 instructions) is shorter than the original crc32 (73 at -O2, 98 at -O3), so
   it can be patched in place into the original ELF, padded with `udf`. The only relocation is
   the PC-relative `bl get_crc_table`. The rest of the binary stays byte-identical. Proof binding
   then follows `safe image-proof` (address range plus `binds`) on the two images. Relinking
   (`CRC32_ASM=`) is for testing. AArch64 `nocompiler verify` support is a separate, larger item,
   not needed for the first result.

## Order of steps

1. **Done**: fetch, build, harness, rewrite, differential test, profiles (cost model;
   [RESULTS.md](RESULTS.md)).
2. **Done**: generic CRC lemma, in new files only.
   - `lean/NoCompiler/Crc/{Linear,Basic,Arm64}.lean`, audited in `lean/TypedTests/CrcAudit.lean`.
   - `crcByte_table`: the C table step equals `crcByte`.
   - `evalCrc32_eq_crcLE`: every `CRC32{B,H,W,X}` and `CRC32C*` of upstream's evaluator is the
     byte-wise CRC.
   - `crc32x_eq` and `crc32b_eq` are the forms the proof needs.
   - Kernel only (propext, Classical.choice, Quot.sound). `lake env lean` checks the bridge in
     about 13 s.
3. A64 profile for CRC32 and its tests (steps 2 and 3). Owned by the second agent
   (bench/unzip-crc32-b).
4. The run-time-checked variant `asm/crc32_x_checked.s` and its cost (step 5a). Owned by the
   second agent.
5. Functional proofs of the original and both rewrites (step 4); measure proof time.
6. In-place patch and image binding (step 6). Owned by the second agent.
7. Write-up: modeled speedups (V2, N1), the comparison table from the brief (guarantees, proof
   time, open source), and the stated limits.
