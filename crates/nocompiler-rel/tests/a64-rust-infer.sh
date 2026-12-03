#!/usr/bin/env bash
# Run with a built nocompiler and a built Lean project.
# Usage: crates/nocompiler-rel/tests/a64-rust-infer.sh /path/to/nocompiler
set -euo pipefail
bin=$(realpath "${1:-target/release/nocompiler}")
root=$(cd "$(dirname "$0")/../../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export REL_MEM=${REL_MEM:-4G} REL_TIMEOUT=${REL_TIMEOUT:-60}
cd "$root"

run() {
    local name=$1 expected=$2 assertion=$3
    shift 3
    local rc=0
    /usr/bin/time -f '%e' -o "$tmp/$name.time" "$bin" equiv prove "$@" \
        --no-dag --kernel --prove --keep "$tmp/$name" >"$tmp/$name.json" || rc=$?
    if [[ $rc != "$expected" ]] || ! jq -e "$assertion" "$tmp/$name.json" >/dev/null; then
        cat "$tmp/$name.json" >&2
        return 1
    fi
    jq --arg case "$name" --arg wall "$(tail -1 "$tmp/$name.time")" \
        '{case: $case, wall_seconds: ($wall | tonumber), status, proof, inference,
          candidates, propose_seconds, lean_search_seconds, infer_seconds, kernel_seconds}' \
        "$tmp/$name.json"
}

a64=examples/rel/a64
proved='.status == "proved" and .mode == "kernel"'
rust_loop="$proved and .inference == \"rust\" and .nodes > 0 and .candidates > 0"
run pair-rust 0 "$rust_loop" \
    "$a64/pair_sum.s:sumL" "$a64/pair_sum.s:sumR" --target aarch64 --infer rust
run pair-default 0 "$proved and .inference == \"lean\"" \
    "$a64/pair_sum.s:sumL" "$a64/pair_sum.s:sumR" --target aarch64
run spill-rust 0 "$rust_loop and .zone == 16" \
    "$a64/pair_spill.s:spill" "$a64/pair_spill.s:reg" --target aarch64 --infer rust --pre '16 <=u sp'
rg -q '^  slot L sp - 16 8 =' "$tmp/spill-rust/cert.txt"
run spill-lean 0 "$proved and .inference == \"lean\"" \
    "$a64/pair_spill.s:spill" "$a64/pair_spill.s:reg" --target aarch64 --infer lean --pre '16 <=u sp'
# The samples request zero result registers and therefore agree. The typed
# observation still includes x0, so Lean must reject the proposed certificate.
run wrong-typed 1 '.status == "unknown" and .candidates > 0 and .inference == "rust" and (.why | length > 0)' \
    "$a64/const1.s:cst" "$a64/const2.s:cst" --target aarch64 --infer rust --outs ''
run rv64-default 0 "$proved and .candidates > 0" \
    examples/rel/sum.s:sum examples/rel/sum_endptr.s:sum_endptr --target riscv64
