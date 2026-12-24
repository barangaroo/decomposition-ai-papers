#!/bin/bash
# Regenerate the two finite interval covers of Theorem 7 (three-digit case), check them with
# independent readers that do not use the search code, then try 14 corruptions.
# Needs: a C++17 compiler with signed 128-bit integers (clang++ or g++), Python >= 3.9.
# Uses 16 threads. Writes only into ./out (overwritten on each run).
set -eu
cd "$(dirname "$0")"
CXX="${CXX:-clang++}"
PY="${PY:-python3}"
rm -rf out && mkdir -p out/core out/bulk
for part in core bulk; do
    "$CXX" -std=c++17 -O3 -Wall -Wextra -Werror -pthread "$part.cpp" -o "out/$part-run"
done
"$CXX" -std=c++17 -O3 -Wall -Wextra -Werror -pthread verify_core.cpp -o out/reader
# Search (produces word lists only).
out/core-run 11 4 out/core > out/core-search.txt
out/bulk-run 6 10 out/bulk > out/bulk-search.txt
# Independent readers.
out/reader out/core
"$PY" -B verify_bulk.py
# Corruptions, -O refusals and exact endpoint inequalities.
"$PY" -B stress.py
