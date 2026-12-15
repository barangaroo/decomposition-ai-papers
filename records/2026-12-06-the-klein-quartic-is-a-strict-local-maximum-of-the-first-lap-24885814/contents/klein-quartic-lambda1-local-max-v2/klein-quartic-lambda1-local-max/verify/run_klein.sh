#!/usr/bin/env bash
# Runs every check in this archive. Needs: clang (C99), python3 with sympy and mpmath.
# Usage: bash verify/run_klein.sh        (set PY=/path/to/python3 to choose the interpreter)
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="${PY:-python3}"
cd "$HERE"
"$PY" -c "import sys, sympy, mpmath; print('python', sys.version.split()[0], 'sympy', sympy.__version__, 'mpmath', mpmath.__version__)"
clang --version | head -1

echo "=== 1. Build certify_klein_core.c (clang -O3 -std=c99 -Wall -Wextra -Werror, no -lm) ==="
rm -f certify_klein_core
clang -O3 -std=c99 -Wall -Wextra -Werror certify_klein_core.c -o certify_klein_core

echo "=== 2. Static checks: no float/double/math.h/fenv.h in the C source, no libm symbols in the binary ==="
if grep -nE '\b(float|double)\b|math\.h|fenv\.h' certify_klein_core.c; then echo "ERROR: floating-point token in certify_klein_core.c"; exit 1; fi
echo "source scan: 0 matches"
if nm -u certify_klein_core | grep -E '(_sin|_cos|_tan|_exp|_log|_pow|_sqrt|_fabs|_fma|_floor|_ceil|_round)'; then echo "ERROR: libm symbol in certify_klein_core"; exit 1; fi
echo "symbol scan: 0 matches"

echo "=== 2b. Representation stability certificate (exact representation within 1e-13 of the closed-form generators) ==="
"$PY" certify_reps_klein.py

echo "=== 3. Author verifier: Theorems 1-5, mpmath.iv cross-check of the C integrals, 9 mutation tests ==="
t0=$(date +%s)
"$PY" verify_klein_local_max.py --cert ../data/klein_certificates.json --mutation-test
echo "author verifier wall time: $(( $(date +%s) - t0 )) s"

echo "=== 4. Independent checks (written separately from the author code) ==="
t0=$(date +%s)
"$PY" cleanroom/cleanroom_verify_klein_algebra_and_geometry.py
echo "independent check A wall time: $(( $(date +%s) - t0 )) s"
t0=$(date +%s)
"$PY" cleanroom/cleanroom_verify_klein_intervals.py
echo "independent check B wall time: $(( $(date +%s) - t0 )) s"

echo "=== 5. SHA-256 of the checked files ==="
(cd .. && shasum -a 256 data/klein_certificates.json verify/certify_klein_core.c verify/verify_klein_local_max.py verify/certify_reps_klein.py verify/rep_stability_klein.py verify/cleanroom/*.py verify/run_klein.sh)
echo "run_klein.sh: all steps exited 0"
