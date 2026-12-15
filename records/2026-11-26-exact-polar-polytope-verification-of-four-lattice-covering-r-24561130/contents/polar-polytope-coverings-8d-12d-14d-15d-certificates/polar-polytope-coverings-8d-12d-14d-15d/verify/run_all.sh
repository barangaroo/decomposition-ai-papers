#!/bin/sh
set -eu
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
mkdir -p logs build

echo "=== Compiling independent C++20 Polar Verifier ==="
c++ -O3 -std=c++20 -Wall -Wextra verify/verify_polar_cpp.cpp -o build/verify_polar_cpp

for cert in \
  data/kfold_d8_k3_E8_r1str_a1_7_polar_cert.json \
  data/d12_gamma_K12_a_neg1_2_b_5_6_polar_cert.json \
  data/d14_theta_A14r3_S11xS4_b8_7_polar_cert.json \
  data/d15_gamma_projBW16_vmin_polar_cert.json
do
  base="$(basename "$cert" .json)"
  echo "=== [Python stdlib] $base ==="
  python3 verify/verify_polar_py.py "$cert" | tee "logs/${base}_py.log"
  echo "=== [C++20 exact] $base ==="
  ./build/verify_polar_cpp "$cert" | tee "logs/${base}_cpp.log"
done

echo "=== ALL 4 CERTIFICATES DUAL-VERIFIED ==="
