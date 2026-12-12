#!/bin/bash
# Checked-in generated files that their recorded command reproduces (ci.yaml, job `check`): each
# generator is rerun into a temp dir and its output compared byte for byte with the repository's.
#
#   scripts/ci/regen-check.sh   needs target/release/nocompiler-rel (cargo build --release -p nocompiler-rel)
#
# Covered:
#   person conv/cert/{reorder-img.cert, reorder-img-labels-r.json, reorder-block-img.cert}
#     from conv/cert/reorder.cert without its `use` lines (conv/scripts/regen-certs.sh says why).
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
for f in reorder-img.cert reorder-img-labels-r.json reorder-block-img.cert; do
  if cmp -s "$work/$f" "$conv/cert/$f"; then
    echo "ok   $conv/cert/$f"
  else
    echo "DIFF $conv/cert/$f (rerun $conv/scripts/regen-certs.sh)"; diff "$conv/cert/$f" "$work/$f" | head -20
    fail=1
  fi
done
exit $fail
