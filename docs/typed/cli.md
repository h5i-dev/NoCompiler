# Verification commands

`nocompiler safe --help` and `nocompiler equiv --help` list the commands. The standalone `nocompiler-typed check|link` and `nocompiler-rel` take the same arguments as the unified commands.

## Inputs

`safe check` reads typed assembly. It selects the target from `--target`, a recognizable linked image, or assembly detection, with RV64 as the fallback. `--prove` requires both `--image FILE.elf` and `--export-lean OUT.lean`. `safe link` checks groups of RV64 files.

`equiv check` and `equiv infer` accept RV64 linked `FILE:ENTRY:SIZE` ranges, with decimal or `0x` numbers. `equiv prove` takes two `FILE.s[:FUNCTION]` inputs and accepts `--target` for ambiguous assembly.

## Status and exit codes

Clap usage errors exit **2**, with diagnostics on stderr. Explicit help exits **0**.

- `safe check` exits **0** on checker acceptance or success of a requested proof, **1** on rejection or an unestablished requested proof, and **3** on invalid input or artifact I/O failure. `--ledger FILE` writes JSON with `schema_version`, `target`, `checker_status`, and `status` (`checker-accepted`, `checker-rejected`, `proved`, or `unknown`). `proof_attempt` is present for proof requests that reach reporting. Inspect function evidence and assumptions when interpreting `proved`. Independent accepted functions can have proof evidence even when another function was rejected and the command exits **1**. The detailed ledger and `--export-json` records retain architecture-specific fields. An accepted file can include assumed contracts and even have no safe body to check.
- `safe prove` emits JSON Lines, with each row's `result` carrying the proof or failure detail. Exit **0** means the selected proof work succeeded, **1** means the requested proof work was unestablished, and **3** covers unreadable source, unknown function selections and result-file errors. The per-job cap defaults to 4 GiB (`--mem` or `KERNEL_MEM`). `--ledger-from` rebuilds a report from supplied JSON Lines and trusts their provenance and correspondence to the current source.
- `safe verify-text --json` emits `matches` (**0**) or `differs` (**1**) with rules and line numbers. Invalid input exits **3**. This checks the relationship between assembly text and a relocatable object. Proof of the annotated contract is separate.
- `equiv check --json` emits `checker-accepted` (**0**) or `unknown` (**1**), with the reasons and provenance of lemmas used. The straight-line Rust checker may rely on user-supplied facts and assumed lemmas. `equiv infer --json` emits candidates (**0**) or reports no candidates (**1**); it includes a sampled divergence when one was observed. Linked-range load errors exit **3**. Without `--json`, inference retains the certificate text stream.
- `equiv prove` emits one versioned JSON object. Read `status` first. `checker-accepted` (**0** without `--prove`) describes checker evidence. `proved` (**0**) describes an accepted Lean theorem. `--prove` requires proof success for exit **0**, even on routes that return checker acceptance. `unknown` (**1**) covers rejection or failure to establish the requested result. `--sides` reports linked images and labels with status `sides` and exit **0**. Unreadable or differently targeted sources, invalid output register selections, and unsupported AArch64 options exit **3**. The driver can report `resource-limit` (**5**) and `tool-error` (**6**). Backend errors currently include some malformed assembly, certificate and option inputs, and some proof failures appear as `unknown`; the backend does not classify every failure uniformly.
- `verify` has its own versioned JSON contract. The current entry point requests kernel proof mode and only succeeds when the replacement path reports a theorem. See [RV64 replacement proofs](relational.md#replacement-proofs-verify) for the theorem, fixed observations, original-caller-domain conditions, and linked ELF identities. Use `verify --help` for the supported inputs.

Some options apply only to particular proof routes. Inspect the emitted theorem to confirm the assumptions and observations it uses.

The existing `equiv prove` fields include the proof class where available, such as `partial`, `total`, or `total-left`. Defaults may use compiled Lean evaluation. Inspect the reported mode, generated theorem and axiom list where available for the trust basis. `--kernel` requires a proof result reported in kernel mode. If a route produces a proof in another mode, the CLI reports `proof-mode-mismatch` and exits **1**. Use `--no-dag` to select the path checker when a shared-graph route gives a mode mismatch. Reporting of resource failures still varies by backend. The CLI sets a default 4 GiB job limit for `equiv prove` (`--mem` or `REL_MEM`). Enforcement depends on how the driver launches Lean.

A rejected certificate, unsupported path, or unsuccessful proof search leaves the claim unknown. A random sample that reports differing results is a candidate witness. The input must satisfy the intended precondition, and both executions and their observations must be reproducible before treating it as a counterexample to that claim. The CLI currently has no common, replay-validated counterexample format. [Trust and machine models](../isa/trust.md)

## Compiled objects: `safe skeleton`, `annotate`, `verify-text`

These take a function from a relocatable object (`.o`) into the checkers and keep the text tied
to the bytes. `nocompiler compile` runs the whole pipeline for supported C, C++ and Rust.

```sh
clang --target=riscv64-linux-musl -march=rv64im_zba_zbb -mabi=lp64 -mno-relax -O2 \
      -ffunction-sections -fdata-sections -c memchr.c -o memchr.o
nocompiler safe skeleton memchr.o --function memchr -o memchr.skel.s
nocompiler safe annotate memchr.skel.s memchr.ann -o memchr.s     # add the #: lines
nocompiler safe verify-text memchr.s memchr.o --ann memchr.ann    # still the compiled code?
nocompiler safe check memchr.s --object memchr.o
```

**`safe skeleton OBJ.o --function SYM [--target riscv64|aarch64] [-o OUT.s]`** writes the
function as assembly that clang re-assembles to the same bytes and relocations (target from
`e_machine` by default).

- Branch targets become labels: `.L<sym>_<offset>` (RISC-V), `.Lo<offset>` (AArch64).
- Relocations are written with their symbols. RISC-V: `call`/`tail`, `%pcrel_hi`/`%pcrel_lo`
  (with a `.Lpcrel_<offset>` label), branch and `jal` targets. AArch64: `bl`/`b`, `adrp`,
  `:lo12:`. Any other relocation is an error (exit 3).
- Local data the function references is copied after it with the object's flags and bytes. On
  AArch64 each copied `.rodata.X`/`.data.X`/`.bss.X` defines a label `X` with dots replaced by
  `_`.
- Every instruction line ends in `# <offset>: <word>` (RISC-V) or `// <offset>: <word>`
  (AArch64), in llvm-objdump's spelling.

**`safe annotate SKELETON.s SPEC [-o OUT.s]`** inserts annotation lines from a `.ann` file:

```text
# lines before the first block are the header
#: fn memchr [s, n]
#:   in a0: int(s), a2: int(n)
[at .Lmemchr_1c]
#: inv [p, m] a0: int(p), a2: int(m) where ...
```

`[header]` may start the header explicitly; `[at LABEL]` lines go after that label. A block for
a missing label, or a second block for a label, is an error (exit 3).

**`safe verify-text FILE.s OBJ.o [--function SYM] [--ann SPEC]`** checks that the file is
exactly the object's function. Each difference is printed as `FILE:LINE: [rule] message` (exit
1); a match exits 0.

| Rule | Checks |
| --- | --- |
| `text-skeleton` | the file is the skeleton plus `#` lines; with `--ann`, exactly `annotate(skeleton, SPEC)` |
| `text-assemble` | clang (`$CLANG`) assembles it |
| `text-bytes` | the function's bytes equal the object's |
| `text-reloc` | same relocations (offset, type, symbol, addend) |
| `text-data` | every data section has the object's type, size and bytes |
| `text-encoding` | every `<offset>: <word>` comment matches the object |

`safe check FILE.s --object OBJ.o` compares only the checked instructions (I15).
