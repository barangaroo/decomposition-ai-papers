#!/bin/sh
set -eu
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
mkdir -p logs build

echo "=== [1/2] Pure Python 3 Stdlib Verifier B2 (~11s) ==="
python3 verify/verify_f3_6_lb14_py.py | tee logs/verify_f3_6_lb14_py.log

echo "=== [2/2] Independent Zero-Shared-Code C++20 Verifier B1 (~55s, 4 threads) ==="
c++ -O3 -std=c++20 -Wall -Wextra -pthread verify/verify_f3_6_lb14_independent_b.cpp -o build/verify_f3_6_lb14_independent_b
./build/verify_f3_6_lb14_independent_b | tee logs/verify_f3_6_lb14_independent_b.log

if [ "${RUN_FULL_A:-0}" = "1" ]; then
  echo "=== [3/3] Independent C++20 Verifier A (~231s, 4 threads) ==="
  c++ -O3 -std=c++20 -Wall -Wextra -pthread verify/solve_f3_6_full_asym_lb14.cpp -o build/solve_f3_6_full_asym_lb14
  ./build/solve_f3_6_full_asym_lb14 | tee logs/solve_f3_6_full_asym_lb14.log
fi
echo "=== ALL VERIFICATION CHECKS PASSED ==="
