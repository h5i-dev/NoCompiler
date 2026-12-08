#!/bin/sh
# Builds test_conv (test_conv.c + conv_fast.s + nc_pair_dot) and runs it under qemu-riscv64.
# QEMU (default qemu-riscv64) and PAIR_DOT (A's pair-dot-optimized.s) may be overridden.
set -e
cd "$(dirname "$0")"
: "${QEMU:=qemu-riscv64}" "${PAIR_DOT:=nc_pair_dot.s}"
W=$(mktemp -d)
CF="--target=riscv64-unknown-elf -march=rv64g_zbb -mabi=lp64d -mno-relax"
clang $CF -ffreestanding -fno-builtin -O1 -c -o "$W/t.o" test_conv.c
clang $CF -c -o "$W/f.o" conv_fast.s
grep -v '^#' "$PAIR_DOT" > "$W/p.s" && clang $CF -c -o "$W/p.o" "$W/p.s"
ld.lld -static -e _start -o "$W/test_conv" "$W/t.o" "$W/f.o" "$W/p.o"
"$QEMU" "$W/test_conv"
