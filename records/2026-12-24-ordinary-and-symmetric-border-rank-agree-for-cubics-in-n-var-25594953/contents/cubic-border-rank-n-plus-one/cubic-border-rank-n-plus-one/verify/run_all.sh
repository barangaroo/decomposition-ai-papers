#!/bin/bash
# Run every verification program from the archive root: bash verify/run_all.sh
set -euo pipefail
cd "$(dirname "$0")"
for f in verify_singular_hessian.py verify_border_examples.py verify_noncommuting.py; do
  echo "== python3 -B $f"; python3 -B "$f"
done
echo "== python3 -B stress.py (mutation runs and -O refusal included)"; python3 -B stress.py
echo "ALL PROGRAMS EXITED 0"
