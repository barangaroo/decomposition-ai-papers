#!/usr/bin/env bash
# Runs every verifier in this package, then the stress tests. Logs go to logs/.
# Requirements: clang++ (C++17, __int128, pthreads), nm, python3 (standard library only).
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs build_tmp
THREADS="${THREADS:-12}"

echo "== 1. Author verifier: verify/independent_cleanroom_verifier.py (drives verify/verify_k54_exact.cpp) =="
time python3 -B verify/independent_cleanroom_verifier.py data/K54_turan_order7_certificate.json verify/verify_k54_exact.cpp | tee logs/author_verifier.log

echo "== 2. Independent clean-room verifier: verify/cleanroom_verify_k54.cpp (includes 2^35 brute-force count) =="
clang++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread verify/cleanroom_verify_k54.cpp -o build_tmp/cleanroom_verify_k54
time ./build_tmp/cleanroom_verify_k54 data/K54_turan_order7_certificate.json --threads "$THREADS" | tee logs/cleanroom_verifier.log

echo "== 3. Independent tamper suite: verify/cleanroom_tamper_k54.py =="
time python3 -B verify/cleanroom_tamper_k54.py build_tmp/cleanroom_verify_k54 | tee logs/cleanroom_tamper.log

echo "== 4. Stress tests: verify/stress.py (independent recomputations, boundary cases, mutations) =="
time python3 -B verify/stress.py | tee logs/stress.log

echo "ALL FOUR STAGES EXITED WITH STATUS 0"
