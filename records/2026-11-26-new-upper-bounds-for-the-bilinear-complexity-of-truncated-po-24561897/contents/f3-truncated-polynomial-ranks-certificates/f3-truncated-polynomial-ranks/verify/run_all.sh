#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p logs
python3 verify/verify_a.py | tee logs/verify_a.log
python3 verify/verify_b.py | tee logs/verify_b.log
python3 verify/split_bounds.py | tee logs/split_bounds.log
echo "=== ALL CHECKS PASSED ==="
