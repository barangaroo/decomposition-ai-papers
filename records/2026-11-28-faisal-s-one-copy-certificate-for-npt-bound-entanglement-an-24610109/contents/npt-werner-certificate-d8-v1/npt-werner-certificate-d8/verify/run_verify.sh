#!/usr/bin/env bash
# One-command check of the package. Needs python3 (standard library only) and a C++20 compiler.
# Nothing is written inside the package: the binary goes to a temporary directory.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG="$(dirname "$HERE")"
CXX="${CXX:-c++}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
export PYTHONDONTWRITEBYTECODE=1

echo "== npt-werner-certificate-d8: verification =="
echo "[1/3] Verifier V1 (Python, integers and fractions only)"
python3 -I "$HERE/verifier_v1_py.py"
echo "[2/3] Compile verifier V2 (C++20)"
"$CXX" -std=c++20 -O2 "$HERE/verifier_v2_cpp.cpp" -o "$WORK/verifier_v2_cpp"
echo "[3/3] Verifier V2 (C++20, own big-integer and rational types)"
"$WORK/verifier_v2_cpp" "$PKG/data/exact_certificates_f2.json"
echo "== ALL CHECKS PASSED =="
