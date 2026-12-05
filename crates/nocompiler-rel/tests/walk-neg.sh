#!/usr/bin/env bash
# Whole-program (walker) accept/reject regressions of review-pr82 ("Negative and positive tests"),
# on the zone toy (lean/RelTests/WalkZoneToy: main calls f twice; f′ moves the spill slot). Every
# rejection here is a checker's: the type checker (nocompiler-typed), the relational checker
# (nocompiler-rel prove) or the walker's table inference (walk-gen --elf, which mirrors the
# kernel's rowCore/rowZ). The kernel-side rejections are in lean/RelTests/WalkNeg.lean.
#
#   crates/nocompiler-rel/tests/walk-neg.sh
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
cargo build --locked --release -q -p nocompiler-rel -p nocompiler-typed
bin=${CARGO_TARGET_DIR:-$root/target}/release
Z=lean/RelTests/WalkZoneToy
F=lean/RelTests/deployment-fixtures
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0
ok() { echo "ok   $1"; }
bad() { echo "FAIL $1: $2" >&2; fail=1; }

# B′ variants of f′ (same size): each breaks one thing
sed 's/ld\ta1, 0(sp)/ld\ts1, 0(sp)/; s/add\ta0, t0, a1/add\ta0, t0, s1/' $Z/fr.s > "$tmp/clobs.s" # s1 clobbered
sed 's/^\tadd\ta0, t0, a1/.Lspin:\tj\t.Lspin/' $Z/fr.s > "$tmp/loop.s"                       # never returns
sed 's/ld\ta1, 0(sp)/ld\tt1, 8(a0)/' $Z/fr.s > "$tmp/oob.s"           # reads 8 bytes past the borrow
# the whole program with the second call's argument moved off the borrowed region
sed '0,/^\tmv\ta0, s1/s//\taddi\ta0, s1, 4/' $Z/p.s > "$tmp/pre.s"
for f in clobs loop oob pre; do
  cmp -s "$tmp/$f.s" $Z/fr.s && bad "$f" "sed did not apply" || true
done

typed() { # name file expect(0 accept / 1 reject)
  local rc=0; "$bin/nocompiler-typed" check "$2" > "$tmp/$1.typed" 2>&1 || rc=$?
  if [[ $3 == 0 && $rc == 0 ]] || [[ $3 == 1 && $rc != 0 ]]; then ok "typed $1 ($(grep -m1 -oE 'REJECTED.*' "$tmp/$1.typed" | cut -c1-100 || echo accepted))"
  else bad "typed $1" "exit $rc"; fi
}
typed candidate $Z/fr.s 0
typed program $Z/p.s 0
typed clobbered-callee-saved "$tmp/clobs.s" 1
typed non-terminating "$tmp/loop.s" 1
typed out-of-bounds "$tmp/oob.s" 1
typed call-precondition "$tmp/pre.s" 1

prove() { # name right expect-verdict expect-typed
  local json
  json=$(timeout 300 "$bin/nocompiler-rel" prove $Z/fl.s "$2" --zone 16 --entry-zone 16 2>/dev/null || true)
  if jq -e --arg v "$3" --argjson t "$4" '.verdict == $v and .typed == $t' <<< "$json" > /dev/null; then
    ok "prove $1 (verdict $3, typed $4)"
  else bad "prove $1" "$(cut -c1-300 <<< "$json")"; fi
}
prove candidate $Z/fr.s accept true
# equivalence alone accepts the out-of-bounds read (its value is unused); only the typed pair,
# which the walker's box needs (Rel.equiv_of_typed), is missing: memory safety rejects it
prove out-of-bounds "$tmp/oob.s" accept false
prove clobbered-callee-saved "$tmp/clobs.s" accept false
prove non-terminating "$tmp/loop.s" reject false

walk() { # name orig cand expect(0/1) [message]
  local rc=0 out
  out=$("$bin/nocompiler-rel" walk-gen --elf "$F/$2" --cand-elf "$F/$3" --region 0x11120:28 --zret 16 --zin 16 \
    --box-ns RelTests.WalkZoneToy --typed RelTests.WalkZoneToy.Typed --bytes-mod B --orig-lean B.o --cand-lean B.c \
    --cand RelTests.WalkZoneToy.Cand --name T --split 1 --out "$tmp/walk-$1" 2>&1) || rc=$?
  if [[ $4 == 0 && $rc == 0 ]] || [[ $4 == 1 && $rc != 0 && $out == *"$5"* ]]; then ok "walk-gen $1 ($(tail -1 <<< "$out" | cut -c1-100))"
  else bad "walk-gen $1" "exit $rc: $out"; fi
}
walk accept walk-toy-orig.elf walk-toy-cand.elf 0
walk changed-unchanged-code walk-toy-orig.elf walk-neg-cchg.elf 1 "differ outside the region"
walk caller-used-register walk-neg-cuse-orig.elf walk-neg-cuse-cand.elf 1 "reads a register not known equal"
walk read-in-zone walk-neg-zread-orig.elf walk-neg-zread-cand.elf 1 "in the zone"
walk indirect-jump walk-neg-jr-orig.elf walk-neg-jr-cand.elf 1 "indirect jump without targets"
walk other-binary walk-neg-shift.elf walk-toy-cand.elf 1 "not ρ = id"

[[ $fail == 0 ]] && echo "walk-neg: ok" || { echo "walk-neg: FAILED"; exit 1; }
