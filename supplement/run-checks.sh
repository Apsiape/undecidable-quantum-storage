#!/bin/sh
# POSIX form of run-checks.ps1: regenerate the listings, require them byte-identical to the
# shipped ones, then run every executable check. One Node.js process at a time, heap 1,536 MiB.
# Usage (Node.js 24, no packages; sha256sum from coreutils), from any directory:
#   sh run-checks.sh                   # everything
#   sh run-checks.sh --skip-mutations  # omit the four mutation campaigns
set -eu
cd "$(dirname "$0")"
mkdir -p results
step() {
  name=$1; shift
  echo "Running $name"
  node --max-old-space-size=1536 "$@" > "results/$name.log" || { echo "Failed: $name"; exit 1; }
}
LISTINGS="machines/LISTINGS/U.json machines/LISTINGS/compact-evaluator.json machines/LISTINGS/compact-quote.hex machines/selector/LISTINGS/V.json machines/selector/LISTINGS/compact-evaluator.json machines/selector/LISTINGS/compact-quote.hex machines/selector/LISTINGS/receiver.rows.json"
before=$(sha256sum $LISTINGS)
step generate-U machines/universal-machine.mjs
step generate-R1 machines/compact-evaluator.mjs
step generate-V machines/selector/v-machine.mjs
step generate-R2 machines/selector/compact-evaluator.mjs
step generate-receiver machines/receiver-machine.mjs 10000000000 1000000 machines/selector/LISTINGS/receiver.rows.json
after=$(sha256sum $LISTINGS)
[ "$before" = "$after" ] || { echo "Regenerated listings differ from the shipped listings"; exit 1; }
echo "Regenerated listings are byte-identical to the shipped listings."
step instances instances.mjs
step geometry-r1 machines/check-geometry.mjs
step geometry-r2 machines/check-geometry.mjs --selector
step selector machines/check-selector.mjs
step valuation machines/test-valuation.mjs
step u1 machines/test-u1.mjs
step physical machines/test-physical.mjs
step receiver machines/test-receiver.mjs
step low-bit machines/test-low-bit.mjs
step whole-repetition-r1 machines/test-compact-evaluator.mjs
step whole-repetition-r2 machines/selector/test-evaluator.mjs
step literal-loads machines/test-instances.mjs
step codec-boundary codec-boundary.mjs
step audit-r1 audit.mjs r1
step audit-r2 audit.mjs r2
if [ "${1:-}" != "--skip-mutations" ]; then
  step mutations-r1 mutations.mjs r1
  step mutations-r2 mutations.mjs r2
  step mutations-family mutations.mjs family
  step table-mutations table-mutations.mjs
fi
echo "All steps passed."
