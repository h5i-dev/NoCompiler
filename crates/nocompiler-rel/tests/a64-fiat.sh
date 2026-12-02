#!/usr/bin/env bash
# AArch64 equivalence on Fiat-Crypto field multiplication (examples/rel/a64/fiat, clang 15;
# examples/rel/a64/gen.sh): the same C at different levels and CPU models must be proved
# equivalent (`nocompiler equiv prove`, the general checker: straight-line code, no
# certificate), broken variants must be rejected. The RISC-V counterpart is fiat.sh.
#
#   crates/nocompiler-rel/tests/a64-fiat.sh [FILTER]
#
# mul25519's precondition: the three 40-byte buffers do not wrap, miss the stack frames (below
# sp, at most 1024 bytes) and the output misses both inputs. Native mode only: the kernel
# proof of one mul25519 pair goes over 12 GB (docs/typed/relational.md).
# Budgets: each Lean run REL_CASE_SECS (default 300), memory REL_MEM (default 8G). Exit 1 on
# any mismatch.
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
TARGET=${CARGO_TARGET_DIR:-$ROOT/target}
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel) || exit 2
BIN=$TARGET/release/nocompiler-rel
command -v jq > /dev/null || { echo "a64-fiat: jq is missing" >&2; exit 2; }
FILTER=${1:-}
CASE=${REL_CASE_SECS:-300}
cd "$ROOT/examples/rel/a64/fiat" || exit 2
ok=0
bad=0
FP=(--outs "" --pre "1024 <=u sp"
  --pre "x0 <=u x0 + 40" --pre "x1 <=u x1 + 40" --pre "x2 <=u x2 + 40"
  --pre "x0 + 40 <=u sp - 1024 || sp <=u x0" --pre "x1 + 40 <=u sp - 1024 || sp <=u x1"
  --pre "x2 + 40 <=u sp - 1024 || sp <=u x2"
  --pre "x0 + 40 <=u x1 || x1 + 40 <=u x0" --pre "x0 + 40 <=u x2 || x2 + 40 <=u x0")
# mul2's: 16-byte buffers
MP=(--outs "" --pre "1024 <=u sp"
  --pre "x0 <=u x0 + 16" --pre "x1 <=u x1 + 16" --pre "x2 <=u x2 + 16"
  --pre "x0 + 16 <=u sp - 1024 || sp <=u x0" --pre "x1 + 16 <=u sp - 1024 || sp <=u x1"
  --pre "x2 + 16 <=u sp - 1024 || sp <=u x2"
  --pre "x0 + 16 <=u x1 || x1 + 16 <=u x0" --pre "x0 + 16 <=u x2 || x2 + 16 <=u x0")

# run EXPECT FN LEFT RIGHT FLAGS...: FN of both files (FN as `L:R` for two different functions)
run() {
    local expect=$1 fn=$2 l=$3 r=$4
    shift 4
    local fl=${fn%%:*} fr=${fn##*:}
    local name="${l}:${fl} ~ ${r}:${fr}"
    case "$name" in *"$FILTER"*) ;; *) return ;; esac
    local t0=$SECONDS j v p got
    j=$(REL_TIMEOUT=$CASE timeout $((CASE * 3)) "$BIN" prove "$l:$fl" "$r:$fr" --prove "$@" \
        2> /dev/null | tail -1)
    v=$(printf '%s' "$j" | jq -r '.verdict // "none"' 2> /dev/null)
    p=$(printf '%s' "$j" | jq -r '.proof // "-"' 2> /dev/null)
    got=$v
    if [ "$v" = accept ] && [ "$p" != partial ]; then got="accept-unproved"; fi
    if [ "$got" = "$expect" ]; then
        ok=$((ok + 1))
        echo "ok   $name: $got ($p, $((SECONDS - t0)) s)"
    else
        bad=$((bad + 1))
        echo "FAIL $name: expected $expect, got $got: $(printf '%s' "$j" | jq -c '.why[0] // .error' 2> /dev/null | cut -c1-200)"
    fi
}

# Fiat's carry_mul (128-bit products: mul, umulh, adds/adc), its carry chain split off
# (fast25519.c) and the pre-shifted form without 128-bit additions (sh13.c, extr). -O1, -O3 and
# -Os are -O2's code but for sh13's -O3 (examples/rel/a64/gen.sh drops the copies).
run accept mul25519 w25519_O2.s w25519_a53.s "${FP[@]}"
run accept mul25519 w25519_O2.s w25519_n1.s "${FP[@]}"
run accept mul25519 w25519_a53.s w25519_n1.s "${FP[@]}"
run accept mul25519 fast25519_O2.s fast25519_a53.s "${FP[@]}"
run accept mul25519 fast25519_O2.s fast25519_n1.s "${FP[@]}"
run accept mul25519 sh13_O2.s sh13_O3.s "${FP[@]}"
run accept mul25519 sh13_O2.s sh13_a53.s "${FP[@]}"
run accept mul25519 sh13_O2.s sh13_n1.s "${FP[@]}"
run accept mul25519 sh13_O0.s sh13_O2.s "${FP[@]}"
# broken on purpose (bad1.c: column 1 adds H0 instead of the carry q0; bad2.c: a shift by 50)
run reject mul25519 sh13_O2.s bad1_O2.s "${FP[@]}"
run reject mul25519 sh13_O2.s bad2_O2.s "${FP[@]}"
# two-limb products and high halves
for l in O2:a53 O2:n1 O0:O2; do
    a=${l%%:*} b=${l##*:}
    run accept mul2 mul_$a.s mul_$b.s "${MP[@]}"
    run accept mulhi mul_$a.s mul_$b.s --outs x0
    run accept madd3 mul_$a.s mul_$b.s --outs x0
done
# different functions: the high half against the high half xor the low half plus c
run reject mulhi:madd3 mul_O2.s mul_O2.s --outs x0

echo "a64-fiat: $ok ok, $bad failed"
[ "$bad" -eq 0 ]
