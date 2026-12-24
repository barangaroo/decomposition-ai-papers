#!/bin/bash
# Exact checks of the two polynomial inequalities for networks with 4, 5 or 6 vertices,
# then the stress test that reads their logs. Run from this directory.
set -eu
cd "$(dirname "$0")"
PY="${PY:-python3}"
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p logs scratch
"$PY" -B flow/check_witness.py
"$PY" -B flow/order.py        > logs/order-clean.log
bash flow/independent.sh      > logs/independent.log
"$PY" -B flow/stability.py    > logs/stability.log
"$PY" -B flow/minors.py       > logs/minors.log
# Timings in the independent log are replaced by <t> in the printed copy only.
for f in order-clean independent stability minors; do echo "== $f"; sed -E 's/ fresh [0-9.e+-]+$/ fresh <t>/' "logs/$f.log"; done
"$PY" -B flow/stress.py
echo "SMALL SIZES: ALL CHECKS SUCCEEDED"
