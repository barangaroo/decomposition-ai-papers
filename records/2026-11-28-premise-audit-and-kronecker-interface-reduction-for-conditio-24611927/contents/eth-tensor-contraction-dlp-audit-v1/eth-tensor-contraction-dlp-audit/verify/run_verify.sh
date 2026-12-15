#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== Running Verifier V1 (Python stdlib int/Fraction) ==="
python3 -B verify/verifier_v1_py.py

echo "=== Compiling & Running Verifier V2 (C++20 BigUInt) ==="
TMP_BIN="$(mktemp -t x67_verifier_v2.XXXXXX)"
trap 'rm -f "$TMP_BIN"' EXIT
clang++ -std=c++20 -O2 -Wall -Wextra -Werror verify/verifier_v2_cpp.cpp -o "$TMP_BIN"
"$TMP_BIN"
echo "=== ALL VERIFIERS PASSED ==="
