#!/bin/bash
# Exact checks for the threshold alpha_6 = log(6/5)/log(10/7) (Section 6 of the paper):
# the path inequality with amplitudes (Proposition 24, two readers), the four polynomial
# inequalities with shares above 1/10 (Proposition 18, two implementations), the
# unit-amplitude control, the elementary constants of Section 6, and the stress file.
# Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
PY="${PY:-python3}"
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
dest=scratch/threshold
rm -rf "$dest" && mkdir -p "$dest"/{path,small}
for src in cover vertices; do
    clang++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror flow/threshold/"$src".cpp -o "$dest/path/$src"
done
"$dest/path/cover" "$dest/path" 2 10 | sed -E 's/^seconds [0-9.e+-]+ /seconds <t> /'
"$dest/path/vertices" "$dest/path"
"$PY" -B flow/threshold/rational.py "$dest/path"
"$PY" -B flow/threshold/shares.py "$dest/small" | sed -E 's/ elapsed [0-9.e+-]+$/ elapsed <t>/'
"$PY" -B flow/threshold/check_shares.py "$dest/small" | sed -E 's/ elapsed [0-9.e+-]+$/ elapsed <t>/'
"$PY" -B flow/threshold/control.py
"$PY" -B flow/threshold/constants.py
"$PY" -B flow/threshold/stress.py "$dest/path" "$dest/small"
echo "THRESHOLD: ALL CHECKS SUCCEEDED"
