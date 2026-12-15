#!/bin/sh
set -eu
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
mkdir -p logs build

echo "=== [1/3] Pure Python 3 Stdlib Verifier B (11-orbit coding proof + schemes + tamper, ~0.7s) ==="
python3 verify/verify_phase2c_part1.py | tee logs/verify_phase2c_part1_py.log

echo "=== [2/3] Pure Python 3 Verifier for Z[y]/(y^3+1)=5, Z[x]/(x^6+1)<=15, and T_8 Farkas Dual (~0.5s) ==="
python3 verify/verify_x6p1_z_and_t8_py.py | tee logs/verify_x6p1_z_and_t8_py.log

echo "=== [3/3] Independent C++20 Zero-Symmetry Verifier A (~82s) ==="
c++ -O3 -std=c++20 -Wall -Wextra verify/verify_phase2c_part1.cpp -o build/verify_phase2c_part1
./build/verify_phase2c_part1 | tee logs/verify_phase2c_part1_cpp.log

echo "=== ALL DUAL VERIFICATION CHECKS PASSED ==="
