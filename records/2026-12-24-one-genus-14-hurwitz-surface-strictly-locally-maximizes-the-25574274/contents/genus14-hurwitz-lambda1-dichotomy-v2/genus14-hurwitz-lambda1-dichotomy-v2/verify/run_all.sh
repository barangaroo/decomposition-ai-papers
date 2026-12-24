#!/usr/bin/env bash
# Rerun every check of the theorems in this archive. Usage (from the archive root):  bash verify/run_all.sh
# (The stress tests are run separately:  cd verify && python3 stress.py)
# Needs: clang (C99, POSIX threads), nm, shasum, Python 3 with sympy, mpmath and NumPy (hurwitz14_reps.py imports NumPy).
# Tested: Apple clang 21.0.0, Python 3.9.6 (Apple developer tools), SymPy 1.14.0, mpmath 1.3.0, NumPy 2.0.2.
# Set PY=/path/to/python to choose the interpreter (the interpreter must import numpy, sympy and mpmath without -I).
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="${PY:-python3}"
"$PY" -c "import sys, numpy, sympy, mpmath; print('interpreter:', sys.version.split()[0], 'numpy', numpy.__version__, 'sympy', sympy.__version__, 'mpmath', mpmath.__version__)"
OUTD="$(mktemp -d)"
trap 'rm -rf "$OUTD"' EXIT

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

echo "=== 2a. Self-test of the per-cell quadrature rule of the C certifier (all four terms, including the mixed term) ==="
"$DIR/certify_hurwitz14_core" --self-test

echo "=== 2b. Representation stability certificate (exact representation within 1e-12 of the closed-form matrices) ==="
"$PY" "$DIR/certify_reps_hurwitz14.py"

echo "=== 3. Main verifier (inputs of Theorems 1-5) + 12 mutation tests ==="
START=$(date +%s)
"$PY" "$DIR/verify_hurwitz14_dichotomy.py" 2>&1 | tee "$OUTD/main.out"
echo "main verifier wall time: $(( $(date +%s) - START )) s"

echo "=== 3b. Regression pins on the printed constants (they depend on the mixed term of the per-cell rule of the C certifier; a regression check, not a proof of the rule) ==="
"$PY" "$DIR/check_constants_hurwitz14.py" "$OUTD/main.out"

echo "=== 4. Second, independently written checker (algebra, systoles, group theory, 1+/- bounds, heat trace) ==="
START=$(date +%s)
"$PY" "$DIR/cleanroom/cleanroom_hurwitz14.py"
echo "second checker wall time: $(( $(date +%s) - START )) s"

rm -f "$DIR/certify_hurwitz14_core"
echo "=== 5. SHA-256 of verified inputs ==="
(cd "$DIR/.." && shasum -a 256 verify/certify_hurwitz14_core.c verify/hurwitz14_reps.py verify/verify_hurwitz14_dichotomy.py verify/certify_reps_hurwitz14.py verify/rep_stability_hurwitz14.py verify/check_constants_hurwitz14.py verify/run_all.sh verify/stress.py verify/cleanroom/cleanroom_hurwitz14.py data/hurwitz14_certificates.json)
echo "ALL STEPS EXITED 0"
