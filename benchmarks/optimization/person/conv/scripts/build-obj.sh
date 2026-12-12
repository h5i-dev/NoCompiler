#!/bin/sh
# conv_cand.o (in $OUT, default conv/): the candidate (nc_conv_patch, nc_conv_guard, nc_conv_body, nc_pair_dot) as a
# relocatable object that a normal linker links in place of the original ConvPerChannel.
# - fixed width (no C extension: `-march=rv64g_zba_zbb`, `.option norvc`) and no linker
#   relaxation (`-mno-relax`, `.option norelax`): the assembler resolves every branch and `jal`
#   inside the section, and the only relocations are six R_RISCV_CALL auipc+jalr pairs
#   (lean/NoCompiler/Rel/ObjLink.lean; this object: Person.Conv.Object). The bytes are the words
#   the Lean proofs read (Person.ConvGuard.codeI) but for those pairs' immediates;
# - two undefined symbols:
#     nc_fallback                                     the original ConvPerChannel (guard false)
#     _ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii   requant (called twice by nc_conv_body)
#   (calls of nc_conv_guard / nc_conv_body / nc_pair_dot are R_RISCV_CALL to symbols of the same
#   section: fixed displacements wherever the section is placed).
# To use it instead of the original: rename the original's symbol to nc_fallback (or
# `--defsym=nc_fallback=<original>`) and make callers reference nc_conv_patch (e.g. `--defsym`,
# `--wrap`, or objcopy --redefine-sym in the caller's object).
# Also builds conv_orig.o (the original + its requant from typed/conv_orig_rq.typed.s, symbols
# conv_orig and mbqm) for the link test (tests/test-link.sh).
set -e
cd "$(dirname "$0")/.."
: "${OUT:=.}"
CF="--target=riscv64-unknown-linux-gnu -march=rv64g_zba_zbb -mabi=lp64d -mno-relax"
{ printf '\t.option norvc\n\t.option norelax\n'; cat src/conv_cand.s; } > "$OUT/conv_cand.obj.s"
clang $CF -c -o "$OUT/conv_cand.o" "$OUT/conv_cand.obj.s"
{ printf '\t.option norvc\n\t.option norelax\n'; cat typed/conv_orig_rq.typed.s; } > "$OUT/conv_orig.obj.s"
clang $CF -c -o "$OUT/conv_orig.o" "$OUT/conv_orig.obj.s"
rm -f "$OUT/conv_cand.obj.s" "$OUT/conv_orig.obj.s"
llvm-objdump -r "$OUT/conv_cand.o" | grep -v 'R_RISCV_RELAX\|^$'
