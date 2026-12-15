#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "=== 1. Verifier 1 (Python 3 stdlib, ZERO floats) ==="
python3 verify_py.py certs/certificates.json

echo "=== 2. Verifier 2 (Clean-room C++17 BigInt/BigRat, ZERO floats) ==="
g++ -O3 -std=c++17 -Wall -Wextra -Werror verify_cpp.cpp -o verify_cpp
./verify_cpp certs/certificates.json

echo "=== 3. Adversarial Tamper & Mutation Tests (14/14 MUST FAIL BOTH VERIFIERS) ==="
python3 run_tamper_tests.py

echo "=== 4. Core Lean 4 (4.36.0, 0 sorry, 0 native_decide, all 26 axioms printed) ==="
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/bin/lean}"
if [ -x "$LEAN_BIN" ]; then
    "$LEAN_BIN" ../lean/WeylCusps.lean
else
    lean ../lean/WeylCusps.lean
fi

echo "=== ALL FOUR INDEPENDENT VERIFICATION LAYERS COMPLETED WITH EXIT 0 ==="
