#!/bin/bash
# Checked-in generated files that their recorded command reproduces (ci.yaml, job `check`): each
# generator is rerun into a temp dir and its output compared byte for byte with the repository's.
#
#   scripts/ci/regen-check.sh   needs target/release/nocompiler-rel and nocompiler-typed
#                               (cargo build --release -p nocompiler-rel -p nocompiler-typed), clang, ld.lld
#
# Covered:
#   person conv/cert/{reorder,reorder-img,reorder-block-img,replay}.cert and reorder-img-labels-r.json
#     (conv/scripts/regen-certs.sh from the inputs it lists), and the Lean definitions converted
#     from them and from pre-l.cert (`cert convert --to lean`): RC, RCI, BCI, XL, replayCert.
#   person Person/Generated/Typed/{ConvOriginal,ConvBody}.lean (conv/scripts/regen-typed.sh: the typed
#     exports of conv/typed/*.typed.s against their objects and images).
#   person Person/Generated/Replay/{Left,Right}.lean (conv/scripts/regen-replay.sh: `cert explore`
#     over conv/cert/replay.cert per side, `cert queries --refute`), only with REGEN_REPLAY=1
#     (~8 min; CI job `regen-replay`).
#   (The dead-stack scans Person/Generated/HotPatch/* are not reproducible: the generator now rejects
#   them, see tests/fixtures/deadstack/.)
# Not covered: Person/Generated/{Mask,Scan}/*.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
fail=0
conv=benchmarks/optimization/person/conv
sh "$conv/scripts/regen-certs.sh" "$work"
for f in reorder.cert reorder-img.cert reorder-img-labels-r.json reorder-block-img.cert replay.cert; do
  if cmp -s "$work/$f" "$conv/cert/$f"; then
    echo "ok   $conv/cert/$f"
  else
    echo "DIFF $conv/cert/$f (rerun $conv/scripts/regen-certs.sh)"; diff "$conv/cert/$f" "$work/$f" | head -20
    fail=1
  fi
done
# A Lean definition `def NAME : T := TERM` (TERM on the same or the next line) against the
# `cert convert --to lean` line LINE (0: the `Cert`, 1: the first reorder block) of CERT.
lean_def() { # FILE NAME CERT LINE [LABELS-R]
  local have want
  have=$(awk -v n="$2" '$0 ~ "^def " n " " { f = 1; sub(/^[^=]*:= */, ""); if ($0 != "") { print; exit } next }
                         f { sub(/^ +/, ""); print; exit }' "$1")
  want=$(target/release/nocompiler-rel cert convert --to lean "$work/$3" ${5:+--labels-right "$conv/cert/$5"} |
    sed -n "$(($4 + 1))p")
  if [ -n "$have" ] && [ "$have" = "$want" ]; then
    echo "ok   $1 ($2)"
  else
    echo "DIFF $1 ($2): not \`cert convert --to lean\` of $conv/cert/$3"
    fail=1
  fi
}
mkdir "$work/typed"
sh "$conv/scripts/regen-typed.sh" "$work/typed"
for f in ConvOriginal ConvBody; do
  g=benchmarks/optimization/person/lean/Person/Generated/Typed/$f.lean
  if cmp -s "$work/typed/$f.lean" "$g"; then
    echo "ok   $g"
  else
    echo "DIFF $g (rerun $conv/scripts/regen-typed.sh)"; diff "$g" "$work/typed/$f.lean" | head -20
    fail=1
  fi
done
if [ "${REGEN_REPLAY:-0}" = 1 ]; then
  mkdir "$work/replay"
  sh "$conv/scripts/regen-replay.sh" "$work/replay"
  for f in Left Right; do
    g=benchmarks/optimization/person/lean/Person/Generated/Replay/$f.lean
    if cmp -s "$work/replay/$f.lean" "$g"; then
      echo "ok   $g"
    else
      echo "DIFF $g (rerun $conv/scripts/regen-replay.sh)"; diff "$g" "$work/replay/$f.lean" | head -c 2000
      fail=1
    fi
  done
fi
cp "$conv/cert/pre-l.cert" "$work/"
lean=benchmarks/optimization/person/lean/Person
lean_def $lean/Conv/FastPath/Reorder/Block.lean RC reorder.cert 1 reorder-labels-r.json
lean_def $lean/Conv/FastPath/Reorder/Image.lean RCI reorder-img.cert 1 reorder-img-labels-r.json
lean_def $lean/Conv/FastPath/Block.lean BCI reorder-block-img.cert 1 reorder-img-labels-r.json
lean_def $lean/Conv/FastPath/Prelude/Left.lean XL pre-l.cert 1
lean_def $lean/Generated/Replay/Certificate.lean replayCert replay.cert 1 reorder-img-labels-r.json
exit $fail
