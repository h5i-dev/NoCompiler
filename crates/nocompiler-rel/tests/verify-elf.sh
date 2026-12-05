#!/usr/bin/env bash
# ELF replacement regressions (AArch64): `nocompiler verify ORIG.elf:SYM PATCHED.elf`.
# Build Lean (lake build NoCompiler) before running. Needs clang and ld.lld.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
if [[ -z ${NOCOMPILER_VERIFY_BIN:-} ]]; then
    cargo build --locked --release -p nocompiler-cli
fi
bin=${NOCOMPILER_VERIFY_BIN:-${CARGO_TARGET_DIR:-$root/target}/release/nocompiler}
export REL_MEM=${REL_MEM:-4G}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# a position-independent executable (ET_DYN, as unzip) with f between _start and g
elf() { # NAME F-BODY G-BODY
    printf '\t.text\n\t.globl _start\n\t.type _start,@function\n_start:\n\tmov x0, #1\n\tmov x1, #2\n\tbl f\n\tb .\n\t.size _start, .-_start\n\t.globl f\n\t.type f,@function\nf:\n%s\n\tret\n\t.size f, .-f\n\t.globl g\n\t.type g,@function\ng:\n%s\n\tret\n\t.size g, .-g\n' \
        "$2" "$3" > "$tmp/$1.s"
    clang --target=aarch64-linux-gnu -c "$tmp/$1.s" -o "$tmp/$1.o"
    ld.lld -pie -o "$tmp/$1.elf" "$tmp/$1.o"
}
elf original $'\tadd x0, x0, x1\n\tlsl x0, x0, #1' $'\tsub x0, x0, x1'
elf rewrite $'\tadd x0, x1, x0\n\tadd x0, x0, x0' $'\tsub x0, x0, x1'
elf wrong $'\tadd x0, x1, x0\n\tadd x0, x0, x1' $'\tsub x0, x0, x1'
elf outside $'\tadd x0, x1, x0\n\tadd x0, x0, x0' $'\tsub x0, x1, x0'

run() {
    local name=$1 expect_code=$2 expect_status=$3
    shift 3
    local rc=0 json
    json=$("$bin" verify "$@" --keep "$tmp/k-$name") || rc=$?
    if [[ $rc != "$expect_code" ]] ||
        ! jq -e --arg status "$expect_status" '.status == $status' <<< "$json" >/dev/null; then
        echo "FAIL $name (exit $rc): $json" >&2
        exit 1
    fi
    echo "ok $name"
    printf '%s\n' "$json"
}

json=$(run rewrite 0 verified-replacement "$tmp/original.elf:f" "$tmp/rewrite.elf" | tail -1)
jq -e '.theorem == "RelCheck.replacement_equiv" and .mode == "kernel" and .target == "aarch64"
    and .elf.outside_identical and .elf.changed_bytes > 0
    and (.axioms - ["Classical.choice", "propext", "Quot.sound"] | length == 0)' <<< "$json" >/dev/null
for side in original replacement; do
    path=$(jq -r --arg s "$side" '.images[$s].path' <<< "$json")
    hash=$(sha256sum "$path")
    jq -e --arg s "$side" --arg h "${hash%% *}" '.images[$s].sha256 == $h' <<< "$json" >/dev/null
done
run outside 3 invalid-input "$tmp/original.elf:f" "$tmp/outside.elf" > /dev/null
run nosym 3 invalid-input "$tmp/original.elf:nosuch" "$tmp/rewrite.elf" > /dev/null
run wrong 1 not-established "$tmp/original.elf:f" "$tmp/wrong.elf" > /dev/null
echo "verify-elf: all passed"
