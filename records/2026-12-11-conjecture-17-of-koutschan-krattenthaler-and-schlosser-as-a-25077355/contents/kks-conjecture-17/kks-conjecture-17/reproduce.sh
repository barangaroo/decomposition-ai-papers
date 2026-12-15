#!/usr/bin/env bash
# Runs the exact checks. Each success line is printed only after assertions that can fail.
# Optional argument: the path of detx41/annc.m from the electronic material of the source paper
# (http://www.koutschan.de/data/det3/detx41.zip). The file is not distributed with this archive.
set -euo pipefail
unset PYTHONOPTIMIZE   # some checks are assert statements; they must not be optimised away
cd "$(dirname "$0")/verify"
python3 check_conjecture17_statement.py
python3 check_cofactor_relations.py
if [ "$#" -ge 1 ]; then
  python3 conjecture_17_check.py --annc "$1"
else
  python3 conjecture_17_check.py
  echo "NOTE: the comparison with the authors' operator file was skipped (no path to detx41/annc.m given)."
fi
echo "=== ALL REPRODUCE CHECKS COMPLETED WITHOUT A FAILED ASSERTION ==="
