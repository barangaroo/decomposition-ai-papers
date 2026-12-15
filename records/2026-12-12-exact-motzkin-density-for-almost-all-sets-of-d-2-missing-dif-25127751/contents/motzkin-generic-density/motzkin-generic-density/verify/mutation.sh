#!/bin/sh
# Mutation tests for sanity.py: each corrupted variant must FAIL. Run from the archive root.
set -u
cd "$(dirname "$0")"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
fails=0
run_mut() { name=$1; shift
  if "$@" > "$work/out" 2>&1; then echo "MUTATION NOT DETECTED: $name"; fails=$((fails+1)); else echo "rejected as expected: $name"; fi; }
# 1. Periodic instead of complementing bits (drop the lattice parity): the minimum becomes 0, not A.
sed 's/sum((bits >> i ^ bits >> k ^ par) \& 1/sum((bits >> i ^ bits >> k) \& 1/' sanity.py > "$work/m1.py"
cmp -s sanity.py "$work/m1.py" && { echo "sed did not apply"; exit 1; }
run_mut "periodic bits" python3 "$work/m1.py"
# 2. Pair inequality with the factor 2 removed.
sed 's/assert p((1, 1)) + p((1, -1)) <= 2 \* h/assert p((1, 1)) + p((1, -1)) <= h/' sanity.py > "$work/m2.py"
cmp -s sanity.py "$work/m2.py" && { echo "sed did not apply"; exit 1; }
run_mut "pair inequality without factor 2" python3 "$work/m2.py"
[ "$fails" = 0 ] && echo "MUTATION TESTS OK: 2 corrupted variants rejected" || { echo "MUTATION TESTS FAILED: $fails"; exit 1; }
