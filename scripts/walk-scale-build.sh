#!/bin/sh
# usage: build.sh SRC OUT  -- compile SRC/modules.txt in order, one lean process each
SRC=$1; OUT=$2
mkdir -p "$OUT"
while read -r m; do
  p=$(echo "$m" | tr . /)
  mkdir -p "$(dirname "$OUT/$p")"
  LEAN_PATH="$LEAN_PATH:$OUT" /usr/bin/time -f "$m WALL %e s MAXRSS %M KB" \
    lean -R "$SRC" -o "$OUT/$p.olean" "$SRC/$p.lean" 2>&1 | grep -E "WALL|error|axioms" | cut -c1-200
done < "$SRC/modules.txt"
