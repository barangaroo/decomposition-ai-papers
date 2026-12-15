#!/bin/sh
# Re-runs every check that fits on a laptop.  Usage:  sh run_all.sh [full]
# "full" also repeats the exhaustive (7,14)_2 search with Method B (about 12 min on 16 threads;
# set THREADS to change).  Needs python3 (standard library only) and a C++20 compiler.
set -e
cd "$(dirname "$0")"
CXX=${CXX:-c++}
THREADS=${THREADS:-16}
mkdir -p build logs
echo "== 1. witnesses: Python verifier =="
python3 verify/verify_all.py --gate0 | tee logs/verify_python_gate0.log
for f in binary_curve_witnesses ternary_and_bilinear_witnesses gpu_control_witnesses; do
  python3 verify/verify_all.py --json witnesses/$f.json | tee logs/verify_python_$f.log
done
echo "== 2. witnesses: C++ verifier =="
$CXX -O2 -std=c++20 verify/verify_all.cpp -o build/verify_all
./build/verify_all --gate0 | tee logs/verify_cpp_gate0.log
for f in binary_curve_witnesses ternary_and_bilinear_witnesses gpu_control_witnesses; do
  ./build/verify_all --json witnesses/$f.json | tee logs/verify_cpp_$f.log
done
echo "== 3. Method A (CPU): no (6,12)_2 =="
$CXX -O3 -std=c++17 -pthread search/method_a_cpu/rmfe_6_12_exact.cpp -o build/rmfe_6_12_exact
./build/rmfe_6_12_exact | tee logs/method_a_6_12.log
$CXX -O3 -std=c++17 -pthread search/method_a_cpu/rmfe_6_12_second.cpp -o build/rmfe_6_12_second
./build/rmfe_6_12_second | tee logs/method_a_6_12_second.log
echo "== 4. Method B: self-tests and controls (includes no (6,12)_2) =="
$CXX -O3 -std=c++17 -pthread search/method_b_two_chain/chain_verify.cpp -o build/chain_verify
./build/chain_verify selftest | tee logs/chain_selftest.log
echo "== 5. ternary and two-embedding searches =="
$CXX -O3 -std=c++20 -pthread search/ternary_and_bilinear/rmfe_f3_exact.cpp -o build/rmfe_f3_exact
./build/rmfe_f3_exact | tee logs/ternary_exact.log
$CXX -O3 -std=c++20 -pthread search/ternary_and_bilinear/bilinear_rmfe_exact.cpp -o build/bilinear_rmfe_exact
./build/bilinear_rmfe_exact | tee logs/bilinear_exact.log
if [ "$1" = "full" ]; then
  echo "== 6. Method B: no (7,14)_2 =="
  ./build/chain_verify run 7 14 4053 $THREADS logs/chain_7_14_poly4053.per_a.log | tee logs/chain_7_14_poly4053.out
fi
echo "ALL DONE"
