#!/bin/sh
# Checks lean/CorrelationsToGeometryChartToManifoldSmooth.lean against the compiled modules of ChartToManifold and RiemannianLink
# (build it with lean -o into ../.tools/leanbuild first).
set -e
T=$(cd ../.tools && pwd)
PATH="$T/lean-4.29.0-linux/bin:$PATH"; export PATH
for M in CorrelationsToGeometryChartToManifold CorrelationsToGeometryRiemannianLink; do
  if [ "$T/leanbuild/$M.olean" -ot $M.lean ]; then
    echo "compiled $M is older than its source: rebuild it first" >&2; exit 1
  fi
done
LP=$(cd "$T/mathlib4" && lake env printenv LEAN_PATH)
LOG=$(mktemp)
LEAN_PATH="$LP:$T/leanbuild" LEAN_NUM_THREADS=2 lean --root=. CorrelationsToGeometryChartToManifoldSmooth.lean > "$LOG" 2>&1 || true
cat "$LOG"
if grep -q 'error' "$LOG"; then echo "CorrelationsToGeometryChartToManifoldSmooth.lean: NOT accepted" >&2; exit 1; fi
rm -f "$LOG"
echo "CorrelationsToGeometryChartToManifoldSmooth.lean: accepted"
