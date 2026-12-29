#!/bin/bash
# Second verifier: every check of the paper, in C++20 with GMP. GMP is looked for in $GMP (default /opt/homebrew).
# The cone checks for four and five steps run beside the other parts. Every part must exit with code 0.
set -euo pipefail
cd "$(dirname "$0")"; G=${GMP:-/opt/homebrew}; O=$(mktemp -d); trap 'rm -rf "$O"' EXIT; D=../data; F=$D/fields.json; rm -f verify2 verify3 verify4 verify5
P=(); for n in 2 3 4 5; do ${CXX:-clang++} -w -O2 -std=c++20 -DSTEPS=$n -I$G/include -L$G/lib verify.cpp -lgmpxx -lgmp -o verify$n & P+=($!); done; for p in "${P[@]}"; do wait $p; done
[ "$(ls $D/certificates/boxes_N5_*of12.json | wc -l)" -eq 12 ] && [ "$(ls $D/certificates/boxes_N4_*of04.json | wc -l)" -eq 4 ] || { echo "FAILED: box files missing"; exit 1; }
part() { ./verify$1 upper $F; ./verify$1 cover $F $D/certificates/boxes_N$1_*.json; ./verify$1 signed; }
./verify5 allcones $F $D/certificates/cones_N5_?.json > "$O/c5" 2>&1 & a=$!
{ ./verify4 allcones $F $D/certificates/cones_N4_?_?.json; ./verify3 allcones $F $D/certificates/cones_N3_?.json; ./verify2 allcones $F $D/certificates/cones_N2_?.json; } > "$O/c4" 2>&1 & b=$!
for n in 2 3 4 5; do part $n; done
wait $b || { cat "$O/c4"; echo "FAILED: cones"; exit 1; }; wait $a || { cat "$O/c5"; echo "FAILED: cones"; exit 1; }
cat "$O/c4" "$O/c5"; [ "$(cat "$O/c4" "$O/c5" | grep -c 'all faces present$')" -eq 4 ] || { echo "FAILED: cones"; exit 1; }
echo "C++ VERIFIER: ALL CHECKS PASSED"
