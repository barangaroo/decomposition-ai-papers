#!/bin/bash
# Second verifier: every check of the paper, in C++20 with GMP. GMP is looked for in $GMP (default /opt/homebrew).
# The parts are independent; the cone check runs beside the others. Every part must exit with code 0.
set -euo pipefail
G=${GMP:-/opt/homebrew}; F="-w -O2 -std=c++20 -I$G/include -L$G/lib verify.cpp -lgmpxx -lgmp"; O=$(mktemp -d); trap 'rm -rf "$O"; rm -f verify4' EXIT
${CXX:-clang++} $F -o verify & c1=$!; ${CXX:-clang++} -DSTEPS=4 $F -o verify4 & c2=$!; wait $c1; wait $c2
n=$(ls ../certificates/boxes_N5_*of12.json | wc -l); [ "$n" -eq 12 ] || { echo "FAILED: $n of 12 box files"; exit 1; }
./verify allcones ../certificates/cones_N5_?.json > "$O/cones" 2>&1 & p=$!
./verify upper ../certificates/obsf_exact_gram_certificates.json
./verify cover ../certificates/boxes_N5_*of12.json
./verify signed
./verify4 signed
wait $p || { cat "$O/cones"; echo "FAILED: cones"; exit 1; }
cat "$O/cones"
echo "C++ VERIFIER: ALL CHECKS PASSED"
