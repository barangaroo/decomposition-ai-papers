#!/usr/bin/env bash
# Runs every check in this archive. Needs: clang and clang++ (C99, C++17 with threads),
# python3 with sympy and mpmath.
# Usage: bash verify/run_all.sh        (set PY=/path/to/python3 to choose the interpreter)
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="${PY:-python3}"
cd "$HERE"
"$PY" -c "import sys, sympy, mpmath; print('python', sys.version.split()[0], 'sympy', sympy.__version__, 'mpmath', mpmath.__version__)"
clang --version | head -1

echo "=== 1. Build certify_bring_core.c (clang -O3 -std=c99 -Wall -Wextra -Werror, no -lm) ==="
rm -f certify_bring_core
clang -O3 -std=c99 -Wall -Wextra -Werror certify_bring_core.c -o certify_bring_core

echo "=== 2. Static checks: no float/double/math.h/fenv.h in the C source, no libm symbols in the binary ==="
if grep -nE '\b(float|double)\b|math\.h|fenv\.h' certify_bring_core.c; then echo "ERROR: floating-point token in certify_bring_core.c"; exit 1; fi
echo "source scan: 0 matches"
if nm -u certify_bring_core | grep -E '(_sin|_cos|_tan|_exp|_log|_pow|_sqrt|_fabs|_fma|_floor|_ceil|_round)'; then echo "ERROR: libm symbol in certify_bring_core"; exit 1; fi
echo "symbol scan: 0 matches"

echo "=== 2b. Representation stability certificate (exact representation within 1e-13 of the closed-form generators) ==="
"$PY" certify_reps_bring.py

echo "=== 3. Author verifier: Theorems 1-6, mpmath.iv cross-check of 17 C integrals, 10 mutation tests ==="
t0=$(date +%s)
TMPD="$(mktemp -d)"
"$PY" verify_bring_local_max.py --cert ../data/bring_certificates.json --mutation-test 2>&1 | tee "$TMPD/author.out"
echo "author verifier wall time: $(( $(date +%s) - t0 )) s"

echo "=== 4. Second checks (written separately from the author code; the C++ program shares the cell quadrature rule) ==="
t0=$(date +%s)
"$PY" cleanroom/cleanroom_bring_v3_part1.py
echo "independent check part 1 wall time: $(( $(date +%s) - t0 )) s"
rm -f cleanroom/cleanroom_bring_v3_part2
clang++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread cleanroom/cleanroom_bring_v3_part2.cpp -o cleanroom/cleanroom_bring_v3_part2
t0=$(date +%s)
"$PY" cleanroom/cleanroom_bring_v3_driver.py 2>&1 | tee "$TMPD/cleanroom2.out"
echo "independent check part 2 wall time: $(( $(date +%s) - t0 )) s"

echo "=== 4b. Regression pins on the printed constants (catch removal of the mixed term in the C certifier and the C++ check, not in the Python cross-check; a regression check, not a proof of the rule) ==="
"$PY" check_constants.py "$TMPD/author.out" "$TMPD/cleanroom2.out"
rm -rf "$TMPD"

echo "=== 5. SHA-256 of the checked files ==="
(cd .. && shasum -a 256 data/bring_certificates.json verify/certify_bring_core.c verify/verify_bring_local_max.py verify/certify_reps_bring.py verify/rep_stability_bring.py verify/check_constants.py verify/cleanroom/*.py verify/cleanroom/*.cpp verify/run_all.sh)
echo "run_all.sh: all steps exited 0"
