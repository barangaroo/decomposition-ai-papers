#!/usr/bin/env bash
# Independent verifiers (written separately from verify/*.c and verify/*.py; they share no code).
# Requires a C++17 compiler and Python 3 with SymPy (pip install sympy).
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
c++ -O2 -std=c++17 -Wall -Wextra -Werror cleanroom_pg4_27.cpp -o cleanroom_pg4_27
t0=$(date +%s); ./cleanroom_pg4_27; t1=$(date +%s); echo "C++ runtime: $((t1-t0)) s"
t0=$(date +%s); "$PY" -u cleanroom_mds.py; t1=$(date +%s); echo "Python runtime: $((t1-t0)) s"
rm -f cleanroom_pg4_27; rm -rf __pycache__
