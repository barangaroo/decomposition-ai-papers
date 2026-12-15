#!/usr/bin/env bash
# Rerun every check in this archive. Usage (from the archive root):  bash verify/run_all.sh
# Needs: clang (C99, POSIX threads), nm, shasum, Python 3 with sympy and mpmath
# (tested: Apple clang 21.0.0, Python 3.12.13, sympy 1.14.0, mpmath 1.3.0). Set PY=/path/to/python to choose the interpreter.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="${PY:-python3}"

echo "=== 1. Build the integer-only C99 certifier ==="
rm -f "$DIR/certify_hurwitz14_core"
clang -O3 -std=c99 -Wall -Wextra -Werror -pthread "$DIR/certify_hurwitz14_core.c" -o "$DIR/certify_hurwitz14_core"

echo "=== 2. Static checks: no floating-point types or libm in the C certifier ==="
if grep -nE '\b(float|double)\b|math\.h|fenv\.h' "$DIR/certify_hurwitz14_core.c"; then
    echo "ERROR: floating-point token found in certify_hurwitz14_core.c"; exit 1
fi
echo "source scan: 0 matches for float|double|math.h|fenv.h"
if nm -u "$DIR/certify_hurwitz14_core" | grep -E '(_sin|_cos|_tan|_exp|_log|_pow|_sqrt|_fabs|_fma|_floor|_ceil|_round)'; then
    echo "ERROR: libm symbol found in certify_hurwitz14_core"; exit 1
fi
echo "symbol scan: 0 libm symbols"

echo "=== 3. Main verifier (inputs of Theorems 1-5) + 12 mutation tests ==="
START=$(date +%s)
"$PY" "$DIR/verify_hurwitz14_dichotomy.py"
echo "main verifier wall time: $(( $(date +%s) - START )) s"

echo "=== 4. Second, independently written checker (algebra, systoles, group theory, 1+/- bounds, heat trace) ==="
START=$(date +%s)
"$PY" "$DIR/cleanroom/cleanroom_hurwitz14.py"
echo "second checker wall time: $(( $(date +%s) - START )) s"

rm -f "$DIR/certify_hurwitz14_core"
echo "=== 5. SHA-256 of verified inputs ==="
(cd "$DIR/.." && shasum -a 256 verify/certify_hurwitz14_core.c verify/hurwitz14_reps.py verify/verify_hurwitz14_dichotomy.py verify/cleanroom/cleanroom_hurwitz14.py data/hurwitz14_certificates.json)
echo "ALL STEPS EXITED 0"
