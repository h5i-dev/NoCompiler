#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for target in rv64 aarch64; do
    triple=aarch64-linux-gnu
    flags=()
    if [[ "$target" == rv64 ]]; then
        triple=riscv64-linux-gnu
        flags=(-march=rv64im -mabi=lp64)
    fi
    for variant in left right; do
        base=0x100000
        define=()
        if [[ "$variant" == right ]]; then
            base=0x180000
            define=(-DEXTRA)
        fi
        clang --target="$triple" "${flags[@]}" "${define[@]}" -c "argc-$target.S" -o "$scratch/fixture.o"
        ld.lld --build-id=none -z max-page-size=4096 -T layout.ld --defsym="BASE=$base" \
            --strip-all "$scratch/fixture.o" -o "$target-$variant.elf"
    done
done

for variant in left right; do
    base=0x100000
    define=()
    if [[ "$variant" == right ]]; then
        base=0x180000
        define=(-DEXTRA)
    fi
    clang --target=riscv64-linux-gnu -march=rv64im -mabi=lp64 "${define[@]}" \
        -c leaf-rv64.S -o "$scratch/leaf.o"
    ld.lld --build-id=none -z max-page-size=4096 -T layout.ld --defsym="BASE=$base" \
        --strip-all "$scratch/leaf.o" -o "rv64-leaf-$variant.elf"
done

clang --target=riscv64-linux-gnu -march=rv64im -mabi=lp64 -DBSS \
    -c argc-rv64.S -o "$scratch/bss.o"
ld.lld --build-id=none -z max-page-size=4096 -T bss.ld --strip-all "$scratch/bss.o" -o rv64-bss.elf
