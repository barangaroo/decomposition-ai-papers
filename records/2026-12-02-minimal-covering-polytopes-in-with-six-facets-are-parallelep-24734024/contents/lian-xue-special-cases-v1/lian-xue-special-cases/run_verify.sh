#!/usr/bin/env bash
# Re-run the standard-library checks of this archive. Run from the archive root.
# Optional: RUN_V2=1 also compiles and runs the C++ verifier (about 16 min).
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs/rerun
echo "[1] 6-facet check (parts A-D)"
python3 -I verify/gate_6facet_check.py | tee logs/rerun/gate_6facet_check.log
echo "[2] Verifier V1 on the 27 certificates"
python3 -I verify/verify_x58_py.py data/x58_certificates.json | tee logs/rerun/verify_V1.log
if [ "${RUN_V2:-0}" = "1" ]; then
  echo "[3] Verifier V2 (C++20)"
  tmp="$(mktemp -d)"
  clang++ -O3 -std=c++20 verify/verify_x58_cpp.cpp -o "$tmp/v2"
  "$tmp/v2" data/x58_certificates.json | tee logs/rerun/verify_V2.log
fi
echo "ALL REQUESTED CHECKS PASSED"
