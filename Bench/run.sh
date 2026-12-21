#!/usr/bin/env bash
# Time egrind against grind on the generated problems.
# Reported time = best of $RUNS wall-clock runs of the file, minus the best run of the same
# file with `sorry` (imports, parsing and elaboration of the statement).
# Usage: Bench/run.sh [--mathlib]   (after `lake build`; --mathlib also times the 100
#        category-theory goals in MathlibTest/Bench, which needs `cd MathlibTest && lake build`)
set -euo pipefail
cd "$(dirname "$0")/.."
RUNS=${RUNS:-3}
python3 Bench/gen.py

best() {  # best wall time in ms over $RUNS runs; "fail" if the file has errors
  local f=$1 b=999999
  # Capture first: under `pipefail`, `lean | grep -q` can report SIGPIPE instead of a match.
  local out
  out=$(lake env lean "$f" 2>&1 || true)
  if grep -q "error" <<<"$out"; then echo fail; return; fi
  for _ in $(seq "$RUNS"); do
    local s e
    s=$(python3 -c 'import time; print(time.time())')
    lake env lean "$f" >/dev/null 2>&1
    e=$(python3 -c 'import time; print(time.time())')
    b=$(python3 -c "print(min($b, round(($e - $s) * 1000)))")
  done
  echo "$b"
}

printf "| %-12s | %9s | %9s |\n" "Problem" "egrind" "grind"
printf "|%s|%s|%s|\n" "--------------" "-----------" "-----------"
for f in Bench/problems/*_sorry.lean; do
  name=$(basename "$f" _sorry.lean)
  base=$(best "$f")
  row="| $(printf %-12s "$name") |"
  for tac in egrind grind; do
    t=$(best "Bench/problems/${name}_${tac}.lean")
    if [ "$t" = fail ]; then cell="fails"; else cell="$((t - base)) ms"; fi
    row="$row $(printf %9s "$cell") |"
  done
  echo "$row"
done

if [ "${1:-}" = "--mathlib" ]; then
  cd MathlibTest
  base=$(best Bench/Baseline.lean)
  row="| $(printf %-12s Category100) |"
  for tac in EGrind Grind; do
    t=$(best "Bench/$tac.lean")
    if [ "$t" = fail ]; then cell="fails"; else cell="$((t - base)) ms"; fi
    row="$row $(printf %9s "$cell") |"
  done
  echo "$row"
fi
