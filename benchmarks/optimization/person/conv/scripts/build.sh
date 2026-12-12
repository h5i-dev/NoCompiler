#!/bin/sh
# src/conv_fast.s from src/conv_fast.c: fixed-width RV64 (no C extension, so the path checker reads it), Zbb.
set -e
cd "$(dirname "$0")/../src"
clang --target=riscv64-unknown-elf -march=rv64g_zbb -mabi=lp64d -mno-relax -O2 -ffreestanding \
  -fno-asynchronous-unwind-tables -fno-stack-protector -fno-builtin -S -o conv_fast.s conv_fast.c
# The candidate for the tool (`verify person-orig.elf:ConvPerChannel conv/src/conv_cand.s:nc_conv_patch`):
# the wrapper, the guard and body, and nc_pair_dot in one file. The requantization and
# nc_fallback stay undefined: the tool binds them (the original's symbol, the trampoline).
{ cat conv_patch.s; grep -v '^\s*\.\(section\s*"\.note\|addrsig\)' conv_fast.s; cat nc_pair_dot.s; } > conv_cand.s
