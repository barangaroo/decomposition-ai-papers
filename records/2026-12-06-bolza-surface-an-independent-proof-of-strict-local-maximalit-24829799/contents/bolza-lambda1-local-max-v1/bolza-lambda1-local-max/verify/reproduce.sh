#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="${PY:-python3}"   # needs sympy and mpmath

echo "=== 1. Fresh C99 build of certify_bolza_core.c (zero-float, no -lm) ==="
rm -f "$DIR/certify_bolza_core"
clang -O3 -std=c99 -Wall -Wextra -Werror "$DIR/certify_bolza_core.c" -o "$DIR/certify_bolza_core"

echo "=== 2. Static zero-float & zero-libm checks ==="
if grep -nE '\b(float|double)\b|math\.h|fenv\.h' "$DIR/certify_bolza_core.c"; then
    echo "ERROR: Forbidden floating-point token found in certify_bolza_core.c!"
    exit 1
fi
echo "Zero-float source scan: OK (0 matches across entire certify_bolza_core.c)"
if nm -u "$DIR/certify_bolza_core" | grep -E '(_sin|_cos|_tan|_exp|_log|_pow|_sqrt|_fabs|_fma|_floor|_ceil|_round)'; then
    echo "ERROR: Forbidden libm symbol found in certify_bolza_core!"
    exit 1
fi
echo "Zero-libm symbol scan: OK (0 math library symbols)"

echo "=== 3. Full Verification + Independent mpmath.iv Cross-Check + 9 Targeted Mutation Tests ==="
"$PY" "$DIR/verify_bolza_local_max.py" --mutation-test

echo "=== 4. SHA-256 Checksums ==="
(cd "$DIR" && shasum -a 256 \
    certify_bolza_core.c \
    verify_bolza_local_max.py \
    generate_certificates.py \
    ../data/bolza_certificates.json \
    reproduce.sh)
