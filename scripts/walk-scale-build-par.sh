#!/bin/bash
# usage: walk-scale-build-par.sh SRC OUT LIST JOBS [TIMEOUT]
# As walk-scale-build.sh, but runs consecutive independent modules (`*.Seg<n>`, `*.Ok<n>`: each
# imports only earlier stages) up to JOBS at a time, each in its own `nc-lean` scope (8G cap).
# Run under `lake env` (for LEAN_PATH), not under nc-lean. Prints per-module and per-stage times.
SRC=$1; OUT=$2; LIST=$3; JOBS=${4:-3}; TMO=${5:-1500}
mkdir -p "$OUT"
export SRC OUT TMO
export LEAN_PATH="$LEAN_PATH:$OUT"
one() {
  m=$1; p=$(echo "$m" | tr . /)
  mkdir -p "$(dirname "$OUT/$p")"
  /usr/bin/time -f "$m WALL %e s MAXRSS %M KB" \
    nc-lean -t "$TMO" -- lean -R "$SRC" -o "$OUT/$p.olean" "$SRC/$p.lean" 2>&1 |
    grep -E "WALL|error|axioms|nc-lean\] exit [1-9]" | cut -c1-200
}
export -f one
kind() { case "$1" in *.Seg[0-9]*) echo Seg;; *.Ok[0-9]*) echo Ok;; *) echo "$1";; esac; }
stage=(); cur=
flush() {
  [ ${#stage[@]} -eq 0 ] && return
  t0=$(date +%s.%N)
  printf '%s\n' "${stage[@]}" | xargs -P "$JOBS" -I{} bash -c 'one {}'
  t1=$(date +%s.%N)
  echo "STAGE $cur (${#stage[@]} modules) WALL $(echo "$t1 - $t0" | bc) s"
  stage=()
}
T0=$(date +%s.%N)
while read -r m; do
  k=$(kind "$m")
  if [ "$k" != "$cur" ]; then flush; cur=$k; fi
  stage+=("$m")
done < "$LIST"
flush
echo "TOTAL WALL $(echo "$(date +%s.%N) - $T0" | bc) s"
