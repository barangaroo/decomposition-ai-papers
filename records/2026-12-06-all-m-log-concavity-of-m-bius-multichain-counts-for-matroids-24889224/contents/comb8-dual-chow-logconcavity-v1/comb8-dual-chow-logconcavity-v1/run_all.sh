#!/usr/bin/env bash
# Runs all four verification layers from the package root. Needs python3, a C++17 compiler (c++), and Lean 4.36.0 (optional layer 4).
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK="$(mktemp -d)"
CPP_BIN="$WORK/verify_cpp"
trap 'rm -rf "$WORK"' EXIT

echo "=== [1/4] Verifier 1: Python standard library, exact integer/Fraction arithmetic ==="
python3 "$DIR/verify/verify_py.py"

echo ""
echo "=== [2/4] Verifier 2: independent C++17 (__int128_t and base-10^9 BigInt), no floating point ==="
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$DIR/verify/verify_cpp.cpp" -o "$CPP_BIN"
"$CPP_BIN" "$DIR/data/certs"

echo ""
echo "=== [3/4] Mutation tests (12 corrupted certificates; both verifiers must reject each) ==="
python3 "$DIR/verify/test_tamper.py" "$CPP_BIN"

echo ""
echo "=== [4/4] Lean 4 file (no Mathlib, no sorry, no native_decide) ==="
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/bin/lean}"
if [ -x "$LEAN_BIN" ]; then
  "$LEAN_BIN" "$DIR/lean/DualChowLogConcavity.lean"
else
  lean "$DIR/lean/DualChowLogConcavity.lean"
fi

echo ""
echo "ALL 4 VERIFICATION LAYERS COMPLETED."
