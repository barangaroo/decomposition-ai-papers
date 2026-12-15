#!/usr/bin/env bash
# Rerun every check in this archive. Usage (from the archive root):  bash verify/run_all.sh
# Needs: clang and clang++ (C99 / C++17), Python 3 with sympy and mpmath (tested: Python 3.12.13, sympy 1.14.0, mpmath 1.3.0).
# Set PY=/path/to/python to choose the interpreter.
set -euo pipefail
DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="${PY:-python3}"
CERT="$DIR/../data/macbeath_certificates.json"

echo "=== 1. Build the integer-only C99 certifier ==="
rm -f "$DIR/certify_macbeath_core"
clang -O3 -std=c99 -Wall -Wextra -Werror "$DIR/certify_macbeath_core.c" -o "$DIR/certify_macbeath_core"

echo "=== 2. Static checks: no floating-point types or libm in the C certifier ==="
if grep -nE '\b(float|double)\b|math\.h|fenv\.h' "$DIR/certify_macbeath_core.c"; then
    echo "ERROR: floating-point token found in certify_macbeath_core.c"; exit 1
fi
echo "source scan: 0 matches for float|double|math.h|fenv.h"
if nm -u "$DIR/certify_macbeath_core" | grep -E '(_sin|_cos|_tan|_exp|_log|_pow|_sqrt|_fabs|_fma|_floor|_ceil|_round)'; then
    echo "ERROR: libm symbol found in certify_macbeath_core"; exit 1
fi
echo "symbol scan: 0 libm symbols"

echo "=== 2b. Representation stability certificate (exact representation within 1e-13 of the closed-form generators) ==="
(cd "$DIR" && "$PY" certify_reps_macbeath.py)

echo "=== 2c. Quadrature-rule constants, mixed-term source scan, widening consistency ==="
"$PY" "$DIR/test_rule_consistency.py"

echo "=== 3. Main verifier (Theorems 1-6 inputs) + 10 mutation tests ==="
START=$(date +%s)
"$PY" "$DIR/verify_macbeath_local_max.py" --cert "$CERT" --mutation-test
echo "main verifier wall time: $(( $(date +%s) - START )) s"

echo "=== 4. Second, independently written checker, part 1 (algebra, geometry; high-precision floating point) ==="
START=$(date +%s)
"$PY" "$DIR/cleanroom/cleanroom_part1.py"
echo "cleanroom part 1 wall time: $(( $(date +%s) - START )) s"

echo "=== 5. Second, independently written checker, part 2 (integer C++17 interval certifier, 6 mutation tests) ==="
START=$(date +%s)
"$PY" "$DIR/cleanroom/cleanroom_driver.py"
echo "cleanroom part 2 wall time: $(( $(date +%s) - START )) s"

echo "=== 6. SHA-256 of verified inputs ==="
(cd "$DIR/.." && shasum -a 256 verify/certify_macbeath_core.c verify/verify_macbeath_local_max.py verify/certify_reps_macbeath.py verify/rep_stability_macbeath.py verify/test_rule_consistency.py verify/cleanroom/cleanroom_part1.py verify/cleanroom/cleanroom_part2.cpp verify/cleanroom/cleanroom_driver.py data/macbeath_certificates.json)
echo "ALL STEPS EXITED 0"
