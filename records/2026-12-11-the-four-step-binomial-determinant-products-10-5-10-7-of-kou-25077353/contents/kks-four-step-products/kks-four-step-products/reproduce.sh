#!/usr/bin/env bash
# Runs the exact checks. Each success line is printed only after assertions that can fail.
set -euo pipefail
unset PYTHONOPTIMIZE   # the checks are assert statements; they must not be optimised away
cd "$(dirname "$0")/verify"
python3 check_fourstep_statement.py
python3 harmonic_product_check.py
python3 second_step_check.py
python3 base_values_check.py
python3 four_step_compression_check.py
python3 dunkl_comparison.py
echo "=== ALL REPRODUCE CHECKS COMPLETED WITHOUT A FAILED ASSERTION ==="
