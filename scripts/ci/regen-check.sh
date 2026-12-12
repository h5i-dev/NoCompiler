#!/bin/bash
# Checked-in generated files that their recorded command reproduces (ci.yaml, job `check`): each
# generator is rerun into a temp dir and its output compared byte for byte with the repository's.
#
#   scripts/ci/regen-check.sh   needs target/release/nocompiler-rel (cargo build --release -p nocompiler-rel)
#
# Covered:
#   person conv/cert/{reorder,reorder-img,reorder-block-img,replay}.cert and reorder-img-labels-r.json
#     (conv/scripts/regen-certs.sh from the inputs it lists), and the Lean definitions converted
#     from them and from pre-l.cert (`cert convert --to lean`): RC, RCI, BCI, XL, replayCert.
# Not covered (their inputs were not recorded, so no command reproduces them):
#   Person/Generated/Typed/* (the original object and image the typed exporter read),
#   Person/Generated/HotPatch/Scans* (the generator now needs `--indirect-call` edges),
#   Person/Generated/Replay/{Left,Right} (`cert explore --emit replay` stops at 0x8dbf4 on the
#     current certificates; their smtCerts come from `cert queries --refute` over the same rows).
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
cp "$conv/cert/pre-l.cert" "$work/"
lean=benchmarks/optimization/person/lean/Person
lean_def $lean/Conv/FastPath/Reorder/Block.lean RC reorder.cert 1 reorder-labels-r.json
lean_def $lean/Conv/FastPath/Reorder/Image.lean RCI reorder-img.cert 1 reorder-img-labels-r.json
lean_def $lean/Conv/FastPath/Block.lean BCI reorder-block-img.cert 1 reorder-img-labels-r.json
lean_def $lean/Conv/FastPath/Prelude/Left.lean XL pre-l.cert 1
lean_def $lean/Generated/Replay/Certificate.lean replayCert replay.cert 1 reorder-img-labels-r.json
exit $fail
