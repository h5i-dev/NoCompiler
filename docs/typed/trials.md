# Trials on real compiler output

Three trials check C code exactly as clang compiles it, with no edits to the instructions. Only
signatures and loop/join annotations are added. A rejection names the first rule that fails.
It is a finding about the rules, not a claim that the function is unsafe.

| trial | target | sources | annotated files | corpus |
| --- | --- | --- | --- | --- |
| musl (RISC-V) | RV64IM + Zba + Zbb | musl 1.2.5 | `examples/musl/<name>.s` (annotations in `examples/musl/ann/`) | `tests/typed/corpus/musl/` (byte copies) |
| musl (AArch64) | AArch64, general registers only | musl 1.2.5 | `tests/typed/corpus/musl-a64/<name>.s` (annotations in `ann/`) | same directory, plus `expected.tsv` |
| note trial | RV64IM + Zba + Zbb | `examples/typed/src/{sum,cobs,hello}.c` | `examples/typed/{sum,cobs,hello}.s` (annotations in `examples/typed/ann/`) | `tests/typed/corpus/note-trial/` |

Each corpus file carries its verdict as `#! expect NAME: …` lines. `cargo test -p nocompiler-typed
--test corpus` checks them (format: `tests/typed/corpus/README.md`). The tables below show these
verdicts, which the current Rust checker produces. Natural loops are the default rule (P1, I36).

Verdicts: **accept**; **reject `rule`** (the corpus rule names); **external** (an `extern fn`
contract with no body to check).

## musl on RISC-V

### Build

- Source: musl 1.2.5 (MIT, `examples/musl/COPYRIGHT`), unmodified. `build.sh` checks the tree
  against `scripts/musl-trial/musl-tree.sha256` (`MUSL_SRC` points at the tree).
- Compiler: clang 15.0.7 (checked by `build.sh`).
- Flags: `--target=riscv64-linux-musl -march=rv64im_zba_zbb -mabi=lp64 -mno-relax -mcmodel=medany
  -fno-pic -fno-jump-tables -O2 -std=c99 -nostdinc -ffreestanding -fno-builtin -frounding-math
  -fno-strict-aliasing -fno-stack-protector -fomit-frame-pointer -fno-unwind-tables
  -fno-asynchronous-unwind-tables -ffunction-sections -fdata-sections -msmall-data-limit=0`.
  - `rv64im_zba_zbb`, no C/A/F/D: the ISA the Lean machine model decodes.
  - `-mno-relax`: the bytes in the object are the bytes that run.
  - `-fno-jump-tables`: computed jumps are outside the profile (S1).
  - `-fno-builtin`: clang does not turn loops into calls to `memcpy`/`memset`.
  - `-msmall-data-limit=0`: word constants go to `.rodata.cst8` (read-only static data), not to
    writable `.sdata`.
- Variants, same source and signatures: `-ic` adds `-mllvm
  -riscv-disable-using-constant-pool-for-large-ints` (constants built inline, no static data);
  `-x` adds that and `-mllvm -jump-is-expensive=false` (`a && b` stays as branches). Every
  variant has the same verdict as its base build.
- Function list, source files and per-function flags: `scripts/musl-trial/functions.txt`.

### Result

Of the 29 functions compiled with the pinned flags, 23 are accepted and 6 rejected. All 8
variants agree with their base build. Lean proves all 28 accepted builds, including 5 variants. malloc and free do not compile without the A extension (`lr/sc`), so
they are `extern` contracts.

Lean: every function the Rust checker accepts is accepted by the Lean checker on the linked
image and kernel-checked (`decide +kernel`, standard axioms only). "search" means the kernel
runs the Presburger search itself. "certs" means it replays recorded certificates, one theorem
per point ([checkers.md](checkers.md) "Certificates"). Time and peak memory are for one Lean process under an
8 GB cap.

| file | function | Rust | Lean kernel proof |
| --- | --- | --- | --- |
| labs | `labs` | accept | search, 3.6 s, 0.7 GB |
| memcmp | `memcmp` | accept | search, 7.6 s, 1.2 GB |
| bcmp | `bcmp` | accept | search, 1.9 s, 0.6 GB |
| memrchr | `__memrchr` | accept | search, 5.9 s, 0.9 GB |
| memchr, memchr-ic, memchr-x | `memchr` | reject `loop-inv` | — |
| strnlen | `strnlen` | accept | search, 6.3 s, 1.0 GB |
| strncmp | `strncmp` | accept | certs, 28 s, 1.6 GB |
| strncmp-x | `strncmp` | accept | search, 15.6 s, 2.1 GB |
| swab | `swab` | accept | search, 7.4 s, 1.2 GB |
| bzero | `bzero` | accept | search, 1.9 s, 0.6 GB |
| memset | `memset` | accept | certs, 89 s, 1.2 GB |
| memcpy | `memcpy` | accept | certs, 635 s, 4.7 GB |
| memcpy-x | `memcpy` | accept | certs, 501 s, 3.8 GB |
| memccpy | `memccpy` | accept | certs, 231 s, 6.0 GB |
| memccpy-ic | `memccpy` | accept | certs, 180 s, 5.5 GB |
| memccpy-x | `memccpy` | accept | certs, 157 s, 4.0 GB |
| memmove | `memmove` | accept | certs, 176 s, 2.3 GB |
| strlen, strlen-ic | `strlen` | reject `loop-inv` | — |
| fwrite | `fwrite` | reject `call-cap` | — |
| wmemcpy | `wmemcpy` | accept | search, 7.6 s, 1.3 GB |
| wmemset | `wmemset` | accept | search, 4.7 s, 0.9 GB |
| wmemcmp | `wmemcmp` | accept | search, 11.2 s, 1.6 GB |
| wmemchr | `wmemchr` | accept | search, 5.2 s, 1.0 GB |
| stpncpy | `__stpncpy` | accept | certs, 224 s, 5.7 GB |
| stpncpy-x | `__stpncpy` | accept | certs, 132 s, 3.3 GB |
| strncpy | `strncpy` | accept | search, 5.2 s, 0.8 GB |
| _Exit | `_Exit` | accept | search, 1.5 s, 0.6 GB |
| __towrite | `__towrite` | accept | search, 12.1 s, 1.7 GB |
| __fwritex | `__fwritex` | reject `profile` | — |
| bsearch | `bsearch` | reject `profile` | — |
| ffsl | `ffsl` | accept | search, 11.1 s, 1.7 GB |
| div | `div` | accept | search, 3.3 s, 0.8 GB |
| a64l | `a64l` | reject `call-sig` | — |
| l64a | `l64a` | accept | certs, 22 s, 1.8 GB |
| malloc-free | `malloc`, `free` | external | — |

Rust checking takes 0.1–115 ms per function; memmove and memcpy are the slowest.

Whole program (`nocompiler-typed link`, I34): the largest closed safe subset has 22 functions,
which are the 23 accepted functions minus strnlen, because strnlen calls the rejected memchr.
There is no recursion and no declaration that differs from its definition. memcpy.s is also proved as a
program (`check --image … --prove --certs`, theorem D `prog_meets`).

Functional correctness on top of the type check (design and line counts:
[value-tracker.md](value-tracker.md)): memcpy and memcpy-x copy `s[0, n)` to `d[0, n)`,
wmemcpy copies `4n` bytes, and wmemset fills `d[0, 4n)` with `c`. All four are kernel-checked
with no hypotheses.

### What the rejections need

None of the remaining rejections is a missing instance of an existing rule. Each needs a
feature that v0 leaves out (decisions.md "Proposals"):

| function | first rejection | needs |
| --- | --- | --- |
| memchr (all builds) | `loop-inv`: `8 ∣ p` at the word loop | **P2**, facts about memory contents across a join. clang joins the unaligned "byte found" exit of the head loop with the aligned exits. The function then re-reads the byte and enters the word loop only if it is not the target. So `8 ∣ p` holds only because "p unaligned ⇒ b[p] = c". |
| strlen, strlen-ic | `loop-inv`: `n ≥ 1` at the byte loop | **P3**, a string capability: "a NUL inside readable memory" is not a v0 signature |
| a64l | `call-sig`: no contract for `strchr` | **P3**. a64l itself is fully unrolled and fine; strchr's contract reads up to a NUL |
| __fwritex, bsearch | `profile`: `jalr` through a register | **P4**, function-pointer types (`f->write`, `cmp`) |
| fwrite | `call-cap`: lent length `size·nmemb` | **P5**, product terms in lengths |
| malloc, free | not compiled (needs A) | stay `extern` contracts |

### Signatures

- `size_t` parameters are `u64(n)`. With `int(n)` and `d ↦ bytes[n]`, `n = 2^64` (`d = 0`) is
  allowed, and the compiled `sltu`/`bltu` tests no longer bound `n`.
- memmove requires `0 ≤ n < 2^63`. musl's fast-path test `s − d − n ≤ −2n` implies disjoint
  ranges only below that bound. For larger `n` it passes overlapping ranges to memcpy (an
  exhaustive search with 2^6 in place of 2^64 finds counterexamples only for `n > 2^5`). musl
  assumes objects of at most `PTRDIFF_MAX` bytes.
- strnlen, strncmp and strncpy require the whole `n` bytes to be readable. C allows a shorter
  readable string if a NUL comes first. swab requires `n ≥ 0`. free's contract does not cover
  `free(NULL)`, which would need a conditional `take`.
- l64a's writable buffer is lent by the signature (`borrow @l64a.s ↦ bytes[7] rw`, I32).
- `fwrite` and `__fwritex` share the fuller `__fwritex` contract (a `Stdio` token for the
  FILE's buffer). Every declaration of a callee is a verbatim copy of its definition, and
  `link.sh` checks this.

### Reproduce

```
MUSL_SRC=…/musl-1.2.5 scripts/musl-trial/build.sh OUT   # pinned build: OUT/<name>.o, .text
scripts/musl-trial/verify.sh OUT        # each .s is skeleton + ann and assembles to the object's bytes
CHECKER=target/release/nocompiler-typed scripts/musl-trial/check.sh OUT   # Rust, --object per file
CHECKER=target/release/nocompiler-typed scripts/musl-trial/link.sh        # whole program
scripts/musl-trial/run-harness.sh OUT   # qemu-riscv64 sanity run (all builds)
lean/scripts/corpus.py --link --why tests/typed/corpus/musl   # Lean verdicts on the linked image
```

`skeletons.sh` regenerates the unannotated skeletons (`nocompiler safe skeleton`), and
`nocompiler safe annotate` merges `examples/musl/ann/<name>.ann` into them ([cli.md](cli.md) "Compiled objects").
A kernel proof of one file is `nocompiler-typed check FILE.s --image LINKED.elf --prove --certs`.
Run one Lean process at a time under a memory cap (`systemd-run -p MemoryMax=8G`). For the
per-point certificate theorems, use `lean/scripts/certgen.py --split`. `s2-intervals.py` lists
the address-interval (S2) violations and the natural loops of each CFG. `--loops interval`
gives the older interval reading, which the corpus records as `#! expect-interval`.

## musl on AArch64

### Build

- Source: musl.libc.org's 1.2.5 tarball, checked against `scripts/musl-trial-a64/musl-tree.sha256`.
  musl's hand-written `src/string/aarch64/*.S` are not used. The trial checks the C.
- Compiler: clang 15.0.7.
- Flags: `--target=aarch64-linux-musl -mgeneral-regs-only -fno-pic -fno-jump-tables -O2 -std=c99
  -nostdinc -ffreestanding -fno-builtin …` (full list in `build.sh`). The flag
  `-mgeneral-regs-only` excludes FP/SIMD, matching RISC-V's lack of F/D/V.
- Functions: the RISC-V list without the RISC-V-only variants, 31 functions in
  `scripts/musl-trial-a64/functions.txt`.

### Result

Of the 29 functions with bodies, 20 are accepted and 9 rejected; malloc and free are external. malloc and free compile here but use
`ldaxr`/`stlxr` and `svc`, which are outside the profile. Lean times are for
`--prove --certs` on the linked image, each file in its own 12 GB memory scope
(`prove.sh`).

| function | Rust | Lean kernel proof |
| --- | --- | --- |
| labs | accept | 1.0 s, 0.6 GB |
| memcmp | accept | 2.5 s, 0.6 GB |
| bcmp | accept | 1.0 s, 0.6 GB |
| __memrchr | accept | 2.1 s, 0.6 GB |
| strnlen | accept | 2.3 s, 0.6 GB |
| swab | accept | 3.4 s, 0.7 GB |
| bzero | accept | 1.2 s, 0.6 GB |
| wmemcmp | accept | 3.2 s, 0.7 GB |
| wmemchr | accept | 2.2 s, 0.6 GB |
| wmemcpy | accept | 8.2 s, 0.9 GB |
| wmemset | accept | 5.4 s, 0.8 GB |
| strncpy | accept | 1.6 s, 0.6 GB |
| strncmp | accept | 5.6 s, 0.8 GB |
| ffsl | accept | 1.2 s, 0.6 GB |
| div | accept | 1.2 s, 0.6 GB |
| memchr | accept | 299 s, 13.0 GB max RSS (shared pages counted; within the 12 GB cgroup) |
| l64a | accept | 9.8 s, 1.6 GB |
| _Exit | accept | 0.4 s, 0.6 GB |
| __towrite | accept | 2.9 s, 0.7 GB |
| __stpncpy | accept | 400 s, 12.1 GB |
| memset | reject `loop-inv` at 0xe4 | — |
| memcpy | reject `loop-inv` at 0x10c | — |
| memccpy | reject `loop-inv` at 0x30 | — |
| memmove | reject `loop-inv` at 0x48 | — |
| strlen | reject `mem-bounds` at 0xc | — |
| bsearch | reject `call-sig` at 0x44 | — |
| fwrite | reject `call-sig` at 0x78 | — |
| __fwritex | reject `profile` at 0x54 | — |
| a64l | reject `call-sig` at 0x1c | — |
| malloc, free | external | — |

Each file's header and `expected.tsv` give notes per function.

### What the rejections need

| function | needs |
| --- | --- |
| memset | a value rule for `orr` of disjoint bits (`(x & 4) \| 24 = (x & 4) + 24`, at 0x90). Without it the loop's entry offset is lost |
| memcpy, memccpy, memmove | annotations for natural loops. The files were annotated for the interval rule, so a back edge reaches a point with no `inv`. memcpy then needs the `n&8 … n&1` tails (`tbz`), as on RISC-V. memccpy and memmove need the `eor` alignment test `(s ^ d) & 7` |
| bsearch, fwrite | **P4**: `blr` of a comparator parameter or of `f->write` loaded from the FILE. clang inlines `__fwritex` into fwrite, so this comes before RISC-V's `size·nmemb` problem |
| __fwritex | **P4**: an indirect tail call `br` of a loaded pointer |
| strlen, a64l | **P3**: contracts that read up to a NUL |

### Differences from RISC-V

- memchr is accepted here. clang unrolls its alignment loop eight times, so there is no join
  that loses the path. `n &&` becomes `cset`/`cbz`, whose rule keeps the case split, and word
  loads need no alignment. Its proof depends on A64-18: `forget` drops a dead `cset` case
  split, or the record keeps 2^8 cases at the joins.
- strncmp's loop test is `subs`, `cset hs`, `cbz`, which the `cset` rule handles. On RISC-V the
  same test is branch-free `sltu`/`and`, which the boolean rules (I29) handle.
- __stpncpy is accepted without an `eor` rule, because AArch64 stores need no alignment. An
  incoming edge whose type entails false does not weaken a join (A64-10).
- memset, memcpy, memccpy and memmove are rejected here and accepted on RISC-V (see above).

### Reproduce

```
MUSL_SRC=…/musl-1.2.5 scripts/musl-trial-a64/build.sh OUT
scripts/musl-trial-a64/verify.sh OUT    # skeleton + ann, same bytes, relocations and data
nocompiler-typed check --target aarch64 tests/typed/corpus/musl-a64/NAME.s
CERTS=1 scripts/musl-trial-a64/prove.sh OUT [names…]   # Lean, 12 GB scope per file
```

## Note trial

The note's own example functions, compiled from the repository's C sources: `sum` (and its
callers `sum2`, `_start` in `sum.c`), `cobs_decode` (`cobs.c`), `write_all` and its caller
`hello` (`hello.c`).

### Build

The RISC-V musl flags, except `-std=gnu99`, because the sources use inline `asm` for `ecall`
(`scripts/typed-trial/build.sh`). `annotate.sh` merges `examples/typed/ann/*.ann` into the
compiled assembly without changing instructions. `check.sh` checks each file with `--object`
against the compiled object, in both loop modes. It then links the programs with `_start`
(`ld.lld -static`) and runs them under qemu-riscv64. `hello` prints `nocompiler` and exits 0.
`sum`'s `_start` exits 24.

### Result

| file | function | Rust | Lean kernel proof (per file) |
| --- | --- | --- | --- |
| sum.s | `sum`, `sum2`, `_start` | accept | 27 s |
| cobs.s | `cobs_decode` | accept (`--loops interval`: reject `cfg`) | 59 s, 1.4 GB |
| hello.s | `write_all`, `hello` | accept | 13 s, 0.7 GB |

The accepted functions depend on these rules and signatures:
- `write_all` needs `write`'s signature as `Env.lean` states it: on success, `n ≥ 1 ⇒ r ≥ 1`
  (I31). Without it the loop has no decreasing measure.
- `_start` borrows its writable `data` through its signature (`borrow @data ↦ bytes[40] rw`,
  I32).
- `cobs_decode` compiles `code != 0xff && src < n` branch-free (`snez`/`sltu`/`and`, I29).
  clang also enters its outer loop in the middle of the loop's address range, which only the
  natural-loop rule accepts.
- `hello` reads `msg` from `.rodata` (I30) and exits by `ecall` 93.

`tests/exec.rs` runs every accepted function 300 times from random states that satisfy the
signature. No run faults.

### Reproduce

```
scripts/typed-trial/build.sh OUT
scripts/typed-trial/annotate.sh OUT
scripts/typed-trial/check.sh OUT
lean/scripts/corpus.py --link tests/typed/corpus/note-trial
```
