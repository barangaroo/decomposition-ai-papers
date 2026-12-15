#!/usr/bin/env bash
# Independent clean-room replay script for finite/ certifications of Theorems A, B, and C.
# Builds all three C++17 enumerators in a fresh temporary directory (both -O3 -Werror and
# -fsanitize=undefined,address), runs all self-tests and brute-force Python cross-checks,
# and replays every locked certification log, verifying every integer count, checksum,
# and solution line byte-for-byte (stripping only wall-clock time=...s).
#
# Usage:
#   bash replay.sh [all|fast] [threads]
#     all  (default): full replay including (2,3,13) H=115 (about 3 minutes on 18 cores)
#     fast:           skips only k=13 H=115 (about 1 minute on 18 cores)

set -euo pipefail

MODE="${1:-all}"
THREADS="${2:-$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 8)}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
TMPDIR_WORK="$(mktemp -d "${TMPDIR:-/tmp}/fc_finite_replay.XXXXXX")"
trap 'rm -rf "$TMPDIR_WORK"' EXIT

echo "=== Building clean-room C++17 binaries in a temporary directory ==="
for base in fc_power_search fc_descent_search fc_p2_except_search; do
    clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread \
        "$SCRIPT_DIR/${base}.cpp" -o "$TMPDIR_WORK/${base}"
    clang++ -std=c++17 -O2 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread \
        "$SCRIPT_DIR/${base}.cpp" -o "$TMPDIR_WORK/${base}_ubsan"
done

echo "=== Running UBSan+ASan self-tests ==="
"$TMPDIR_WORK/fc_power_search_ubsan" selftest
"$TMPDIR_WORK/fc_descent_search_ubsan" selftest
"$TMPDIR_WORK/fc_p2_except_search_ubsan" selftest

echo "=== Running brute-force Python cross-checks and python -O refusal ==="
FC_POWER_BIN="$TMPDIR_WORK/fc_power_search" FC_DESCENT_BIN="$TMPDIR_WORK/fc_descent_search" \
    python3 "$SCRIPT_DIR/crosscheck_small.py"
if python3 -O "$SCRIPT_DIR/crosscheck_small.py" >/dev/null 2>&1; then
    echo "FAIL: crosscheck_small.py did not refuse python -O" >&2
    exit 1
fi
echo "[replay] python -O refusal OK"

# Normalize output by stripping only wall-clock timing fields (time=X.XXXs)
norm() {
    sed -E 's/ time=[0-9]+\.[0-9]+s//g; /^time=[0-9]+\.[0-9]+s$/d'
}

replay_one() {
    local logname="$1"
    shift
    local expected="$SCRIPT_DIR/logs/$logname"
    if [[ ! -f "$expected" ]]; then
        echo "FAIL: missing recorded log $expected" >&2
        exit 1
    fi
    local got="$TMPDIR_WORK/$logname"
    "$@" > "$got"
    if ! diff -u <(norm < "$expected") <(norm < "$got"); then
        echo "FAIL: output mismatch for $logname" >&2
        exit 1
    fi
    echo "[MATCH] $logname ($(grep -oE 'time=[0-9]+\.[0-9]+s' "$got" || echo 'ok'))"
}

echo "=== Replaying locked certification logs (Theorems A, B, C) ==="
# Theorem A1: b^k +/- a^k = 2 y^r (H' = 90 > 68.534)
replay_one thmA1_two_yr_H90.log   "$TMPDIR_WORK/fc_p2_except_search" two_yr 90 "$THREADS"
# Theorem A2: x^2 + y^(2r) = z^k over Z[i] (H_alpha = 50, 80 > 46.883)
replay_one thmA2_gauss_H50.log    "$TMPDIR_WORK/fc_p2_except_search" gauss_2iyr 50 5 "$THREADS"
replay_one thmA2_gauss_H80.log    "$TMPDIR_WORK/fc_p2_except_search" gauss_2iyr 80 5 "$THREADS"
# Theorem B: all (2, j, k) with j, k >= 6 (H = 100 > 97.311)
replay_one thmB_p6_p6_H100.log    "$TMPDIR_WORK/fc_power_search" p6_p6 100 "$THREADS"
# Theorem C (even k = 14, 16, 18): M < 2^(H_sgn + 1) <= 2^107.690 < 2^108
replay_one thmC_d23_2r_H108.log   "$TMPDIR_WORK/fc_descent_search" d23_2r 108 "$THREADS"
# Theorem C (k >= 19): M < 2^(H_sgn + 1) <= 2^91.568 < 2^92
replay_one thmC_kge19_H92.log     "$TMPDIR_WORK/fc_power_search" p3_pk_deep 92 19 91 "$THREADS"
# Theorem C (k = 17): M < 2^(H_sgn + 1) <= 2^95.902 < 2^96
replay_one thmC_k17_H96.log       "$TMPDIR_WORK/fc_power_search" p3_pk_deep 96 17 17 "$THREADS"
# Theorem C (k = 15): M < 2^(H_sgn + 1) <= 2^102.663 < 2^103
replay_one thmC_k15_H103.log      "$TMPDIR_WORK/fc_power_search" p3_pk_deep 103 15 15 "$THREADS"

if [[ "$MODE" == "all" ]]; then
    # Theorem C (k = 13): M < 2^(H_sgn + 1) <= 2^114.664 < 2^115
    replay_one thmC_k13_H115.log  "$TMPDIR_WORK/fc_power_search" p3_pk_deep 115 13 13 "$THREADS"
else
    echo "[SKIP] thmC_k13_H115.log (fast mode; run 'bash replay.sh all' for full k=13 H=115 replay)"
fi

echo "=== ALL REPLAY CHECKS PASSED ==="
