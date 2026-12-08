#!/bin/sh
# conv_fast.s from conv_fast.c: fixed-width RV64 (no C extension, so the path checker reads it), Zbb.
set -e
cd "$(dirname "$0")"
clang --target=riscv64-unknown-elf -march=rv64g_zbb -mabi=lp64d -mno-relax -O2 -ffreestanding \
  -fno-asynchronous-unwind-tables -fno-stack-protector -fno-builtin -S -o conv_fast.s conv_fast.c
