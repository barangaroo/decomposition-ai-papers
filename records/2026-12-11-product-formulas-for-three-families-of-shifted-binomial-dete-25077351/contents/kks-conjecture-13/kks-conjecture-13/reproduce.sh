#!/usr/bin/env bash
# Runs the four exact checks. Each success line is printed only after assertions that can fail.
set -euo pipefail
unset PYTHONOPTIMIZE   # the checks are assert statements; they must not be optimised away
cd "$(dirname "$0")/verify"
python3 check_conjecture13_statement.py --max-x 12 --extra 8
python3 normalisation_check.py
python3 product_check.py
python3 verify.py --max-shift 24
echo "=== ALL REPRODUCE CHECKS COMPLETED WITHOUT A FAILED ASSERTION ==="
