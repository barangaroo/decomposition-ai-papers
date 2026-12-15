#!/bin/sh
set -eu
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
mkdir -p logs build

echo "=== [1/2] Pure Python 3 Stdlib Exact Verifier ==="
python3 verify/verify_2adic_py.py data/alphaevolve_245_exact.json logs/verify_2adic_py_result.json | tee logs/verify_2adic_py.log

echo "=== [2/2] Independent C++20 Exact Integer Verifier ==="
c++ -O3 -std=c++20 -Wall -Wextra -Werror verify/verify_2adic_cpp.cpp -o build/verify_2adic_cpp
./build/verify_2adic_cpp data/alphaevolve_245_exact.json | tee logs/verify_2adic_cpp.log

echo "=== ALL DUAL VERIFICATION CHECKS PASSED ==="
