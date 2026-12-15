#!/bin/sh
# Run from the package root:  sh verify/run_all.sh
# Python 3.8+ standard library only. Writes logs/ .
set -e
mkdir -p logs
echo "== 1. A_11^4 covering radius (full Delaunay tiling check) =="
python3 verify/check_delaunay.py data/d11_gamma_A11_r3_orbit_cert.json 4 | tee logs/check_delaunay_A11_4.log
python3 verify/check_link.py | tee logs/check_link.log
echo "== 2. Colourings, checker 1 =="
for f in data/chi_*.json; do
  python3 verify/check_fib.py "$f" 19/16 | tee "logs/check_fib_$(basename "$f" .json).log" | tail -1
done
echo "== 3. Colourings, checker 2 (re-verifies the A_11^4 certificate itself) =="
for f in data/chi_*.json; do
  python3 verify/verify_fib_2.py "$f" > "logs/verify_fib_2_$(basename "$f" .json).log"
  echo "$f: $(grep -o '"status": "[A-Z]*"' "logs/verify_fib_2_$(basename "$f" .json).log")"
done
