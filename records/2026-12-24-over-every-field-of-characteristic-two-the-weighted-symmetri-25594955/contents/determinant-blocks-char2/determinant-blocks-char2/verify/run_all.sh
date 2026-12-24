#!/bin/bash
# Run both programs from the archive root: bash verify/run_all.sh
set -euo pipefail
cd "$(dirname "$0")"
echo "== python3 -B verify_char2.py"; python3 -B verify_char2.py
echo "== python3 -B stress.py"; python3 -B stress.py
echo "ALL PROGRAMS EXITED 0"
