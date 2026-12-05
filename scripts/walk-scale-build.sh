#!/bin/sh
# usage: walk-scale-build.sh SRC OUT [LIST]
# Compile the modules named in LIST (default SRC/modules.txt) in order, one lean process each,
# sources under SRC, .olean files to OUT. Run under `lake env` (for LEAN_PATH).
SRC=$1; OUT=$2; LIST=${3:-$SRC/modules.txt}
mkdir -p "$OUT"
while read -r m; do
  p=$(echo "$m" | tr . /)
  mkdir -p "$(dirname "$OUT/$p")"
  LEAN_PATH="$LEAN_PATH:$OUT" /usr/bin/time -f "$m WALL %e s MAXRSS %M KB" \
    lean -R "$SRC" -o "$OUT/$p.olean" "$SRC/$p.lean" 2>&1 | grep -E "WALL|error|axioms" | cut -c1-200
done < "$LIST"
