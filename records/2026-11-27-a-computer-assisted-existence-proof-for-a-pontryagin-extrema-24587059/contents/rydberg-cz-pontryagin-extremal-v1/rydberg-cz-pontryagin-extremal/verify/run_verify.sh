#!/usr/bin/env bash
# One-command verification. Needs: bash, python3 (standard library only), a C++20 compiler.
# Usage:  bash verify/run_verify.sh          (from anywhere)
# Override tools with:  CXX=g++ PYTHON=python3.12 bash verify/run_verify.sh
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CERT="$DIR/../data/cz_certificates.json"
PYTHON="${PYTHON:-python3}"
if [ -z "${CXX:-}" ]; then
    for c in c++ g++ clang++; do
        if command -v "$c" >/dev/null 2>&1; then CXX="$c"; break; fi
    done
fi
if [ -z "${CXX:-}" ]; then echo "ERROR: no C++ compiler found (set CXX)"; exit 1; fi

BUILD="$(mktemp -d)"
trap 'rm -rf "$BUILD"' EXIT

echo "=== [1/4] Static check: no inexact-arithmetic types in the verifier sources ==="
# The two verifier files (and only they) must not mention machine real types or complex headers.
if grep -inE 'float|double|cmath|std::complex' "$DIR/verify_cz_cpp.cpp" "$DIR/verify_cz_py.py"; then
    echo "ERROR: forbidden token found in verifier sources"
    exit 1
fi
echo "  [OK] no forbidden tokens in verify_cz_cpp.cpp, verify_cz_py.py"

echo ""
echo "=== [2/4] Compiling C++20 verifier V2 ==="
"$CXX" -std=c++20 -O2 -Wall -Wextra -Werror "$DIR/verify_cz_cpp.cpp" -o "$BUILD/verify_cz_cpp"
echo "  [OK] compiled with -std=c++20 -Wall -Wextra -Werror"

echo ""
echo "=== [3/4] Running C++20 verifier V2 ==="
"$BUILD/verify_cz_cpp" "$CERT"

echo ""
echo "=== [4/4] Running Python verifier V1 ==="
"$PYTHON" -B "$DIR/verify_cz_py.py" "$CERT"

echo ""
echo "======================================================================"
echo " BOTH VERIFIERS PASSED."
echo " This certifies the computational statements listed in the paper's"
echo " section 'What is and is not machine-checked'. It does not certify"
echo " time-optimality, and Gate 3 (M <= 251) is not claimed in the paper."
echo "======================================================================"
