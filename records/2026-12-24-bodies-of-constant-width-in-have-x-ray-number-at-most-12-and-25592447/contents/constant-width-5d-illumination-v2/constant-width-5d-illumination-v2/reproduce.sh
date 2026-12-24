#!/usr/bin/env bash
# Version 2: run every check of version 1 (reproduce_v1.sh, unchanged), then the programs for Theorem 5.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
bash "$ROOT/reproduce_v1.sh"
echo ""
echo "=== Theorem 5 (21 directions): two separately written checks and the stress file ==="
cd "$ROOT/verify"
python3 -B check21.py
python3 -B check21b.py
python3 -B stress.py
echo "ALL CHECKS OF VERSIONS 1 AND 2 COMPLETED WITH EXIT CODE 0."
