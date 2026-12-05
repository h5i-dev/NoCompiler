#!/usr/bin/env bash
# The walker's ELF fixtures (RelTests/WalkElfToy): original and candidate of the zone toy.
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for variant in orig cand; do
    define=()
    if [[ "$variant" == cand ]]; then define=(-DCAND); fi
    clang --target=riscv64-linux-gnu -march=rv64im -mabi=lp64 "${define[@]}" \
        -c walk-toy-rv64.S -o "$scratch/walk.o"
    ld.lld --build-id=none -z max-page-size=4096 -T walk-toy.ld --strip-all \
        "$scratch/walk.o" -o "walk-toy-$variant.elf"
done
