#!/bin/bash
# Exact check of the finite path inequality (5) for path lengths 2..10, both readers,
# corruptions, and the restricted control. Run from this directory.
set -euo pipefail
cd "$(dirname "$0")"
export PY="${PY:-python3}"
mkdir -p scratch
# Wall-clock seconds of the search are replaced by <t>.
bash flow/path/fresh.sh | sed -E 's/^seconds [0-9.e+-]+ /seconds <t> /'
"$PY" -B flow/path_control.py
echo "PATHS: ALL CHECKS SUCCEEDED"
