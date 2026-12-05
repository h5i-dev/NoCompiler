#!/usr/bin/env bash
# The walker's ELF fixtures (RelTests/WalkElfToy): original and candidate of the zone toy.
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for variant in orig cand start-orig start-cand; do
    define=()
    case "$variant" in
        cand) define=(-DCAND) ;;
        start-orig) define=(-DSTART) ;;
        start-cand) define=(-DSTART -DCAND) ;;
    esac
    clang --target=riscv64-linux-gnu -march=rv64im -mabi=lp64 "${define[@]}" \
        -c walk-toy-rv64.S -o "$scratch/walk.o"
    case "$variant" in start-*) out="walk-$variant.elf" ;; *) out="walk-toy-$variant.elf" ;; esac
    ld.lld --build-id=none -z max-page-size=4096 -T walk-toy.ld --strip-all \
        "$scratch/walk.o" -o "$out"
done
