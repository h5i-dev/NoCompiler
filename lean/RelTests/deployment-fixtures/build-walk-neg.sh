#!/usr/bin/env bash
# The walker's negative fixtures (walk-neg-rv64.S): walk-neg-VARIANT.elf.
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for variant in cchg cuse-orig cuse-cand zread-orig zread-cand jr-orig jr-cand shift; do
    case "$variant" in
        cchg) define=(-DCAND -DCCHG) ;;
        cuse-orig) define=(-DCUSE) ;;
        cuse-cand) define=(-DCUSE -DCAND) ;;
        zread-orig) define=(-DZREAD) ;;
        zread-cand) define=(-DZREAD -DCAND) ;;
        jr-orig) define=(-DJR) ;;
        jr-cand) define=(-DJR -DCAND) ;;
        shift) define=(-DSHIFT) ;;
    esac
    clang --target=riscv64-linux-gnu -march=rv64im -mabi=lp64 "${define[@]}" \
        -c walk-neg-rv64.S -o "$scratch/walk.o"
    ld.lld --build-id=none -z max-page-size=4096 -T walk-toy.ld --strip-all \
        "$scratch/walk.o" -o "walk-neg-$variant.elf"
done
