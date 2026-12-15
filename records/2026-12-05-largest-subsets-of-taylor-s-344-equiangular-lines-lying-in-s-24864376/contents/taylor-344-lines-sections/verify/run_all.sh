#!/bin/sh
# Run every check of the paper from this directory. Each step stops the script on failure
# (set -e); every printed result comes from an assertion in the called program.
set -e
cd "$(dirname "$0")"
BIN=${TMPDIR:-/tmp}/taylor-verify-bin
mkdir -p "$BIN"
echo "== compile"
c++ -std=c++17 -O3 -Wall -Wextra taylor_sections.cpp -o "$BIN/taylor-sections"
c++ -std=c++17 -O3 -Wall -Wextra taylor_rank_four.cpp -o "$BIN/taylor-rank-four"
c++ -std=c++17 -O3 -Wall -Wextra taylor_rank_four_direct.cpp -o "$BIN/taylor-rank-four-direct"
echo "== 1. automorphisms of the binary code (Python)"
python3 automorphisms.py
echo "== 2. minimum weight and weight gap, C++ enumeration"
"$BIN/taylor-sections"
echo "== 3. minimum weight and weight gap, independent Python enumeration"
python3 taylor.py
echo "== 4. third generalized weight, C++"
"$BIN/taylor-sections" --rank-three
echo "== 5. third generalized weight, independent Python"
python3 taylor_d3.py
echo "== 6. fourth generalized weight, C++"
"$BIN/taylor-rank-four"
echo "== 7. fourth generalized weight, Python enumeration + direct C++ test"
python3 taylor_rank_four_replay.py "$BIN/taylor-rank-four-direct"
echo "== 8. section witnesses, exact integer rank (Python)"
python3 section_witnesses.py
python3 taylor_witness.py
echo "== 9. section witnesses, 22 modular ranks + Hadamard bound (C++)"
"$BIN/taylor-rank-four" --check-section taylor-rank42-witness.txt 248 42
"$BIN/taylor-rank-four" --check-section taylor-rank41-witness.txt 200 41
"$BIN/taylor-rank-four" --check-section taylor-rank40-witness.txt 168 40
"$BIN/taylor-rank-four" --check-section taylor-rank39-witness.txt 152 39
echo "ALL STEPS EXITED 0"
