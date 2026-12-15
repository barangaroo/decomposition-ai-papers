#!/usr/bin/env bash
# Replay of every computation behind Theorems D, E and F of the paper.
# Builds the four C++17 programs in a temporary directory (-O3 -Werror and UBSan+ASan),
# runs their self-tests and the independent Python cross-checks, reruns the interval
# certifier and the two independent verifiers, and replays the recorded search logs
# line for line (only wall-clock time=...s fields are stripped before comparing).
#
# Usage: bash replay.sh [quick|full] [threads]
#   quick (default, about 12 minutes on 18 cores): every check, Theorem E searches in full (and the search of ext4a_twists, not used in the paper),
#         Theorem D search for 1 <= z <= 2000 (chunk 1 of 5).
#   full: also Theorem D chunks 2-5 (about 52 more minutes) and the Theorem F search (about 15 minutes), and the independent Theorem D search at z = 3000, 5053 (about 12 minutes).
set -euo pipefail
MODE="${1:-quick}"
THREADS="${2:-$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 8)}"
HERE="$(cd "$(dirname "$0")" && pwd)"
W="$(mktemp -d "${TMPDIR:-/tmp}/fc2_replay.XXXXXX")"
trap 'rm -rf "$W"' EXIT

echo "=== Build ==="
for pair in ext1_k11/k11_sieve ext2_25k/fc_25k_sieve ext4a_twists/twists_23_search ext4b_full_sums/full_2_r_r; do
  b="$(basename "$pair")"
  clang++ -std=c++17 -O3 -Wall -Wextra -Werror -pthread "$HERE/$pair.cpp" -o "$W/$b"
  clang++ -std=c++17 -O1 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread "$HERE/$pair.cpp" -o "$W/${b}_ubsan"
done

echo "=== UBSan+ASan self-tests (each includes known solutions as positive controls) ==="
for b in k11_sieve fc_25k_sieve twists_23_search full_2_r_r; do "$W/${b}_ubsan" selftest; done

echo "=== Independent Python cross-checks (brute force on small ranges) ==="
K11_SIEVE_BIN="$W/k11_sieve" python3 -B "$HERE/ext1_k11/crosscheck_k11.py"
FC_25K_BIN="$W/fc_25k_sieve" python3 -B "$HERE/ext2_25k/crosscheck_25k.py"
TWISTS_BIN="$W/twists_23_search" python3 -B "$HERE/ext4a_twists/crosscheck_twists.py"
FULL_2_R_R_BIN="$W/full_2_r_r" python3 -B "$HERE/ext4b_full_sums/crosscheck_full.py"
for s in ext1_k11/crosscheck_k11.py ext2_25k/crosscheck_25k.py ext4a_twists/crosscheck_twists.py ext4b_full_sums/crosscheck_full.py; do
  if python3 -O "$HERE/$s" >/dev/null 2>&1; then echo "FAIL: $s ran under python -O" >&2; exit 1; fi
done
echo "[replay] python -O refused by all four cross-checks"

echo "=== Interval certifier (recomputes certified_ext.json and compares) ==="
mkdir -p "$W/cov"; cp "$HERE/covers_ext/certify_ext.py" "$W/cov/"
(cd "$W/cov" && python3 -B certify_ext.py > certify.out)
python3 - "$HERE/covers_ext/certified_ext.json" "$W/cov/certified_ext.json" <<'PY'
import json, sys
a, b = (json.load(open(p)) for p in sys.argv[1:3])
assert a == b, "certified_ext.json differs from the recomputed one"
print("[replay] certified_ext.json recomputed identically")
PY

echo "=== Independent verifiers ==="
python3 -B "$HERE/verify_ext/verify_covers_ext.py"
VF_EXT_BIN_DIR="$W" python3 -B "$HERE/verify_ext/verify_ext4b_and_k11.py"

norm() { sed -E 's/ ?(total_)?time=[0-9]+\.[0-9]+s//g; s/ gen_time=[0-9]+\.[0-9]+s//g'; }
check() {  # check <recorded log> <line number or 'all'> <command...>
  local rec="$1" ln="$2"; shift 2
  local got; got="$("$@")"
  local want
  if [[ "$ln" == all ]]; then want="$(cat "$rec")"; else want="$(sed -n "${ln}p" "$rec")"; fi
  if ! diff <(printf '%s\n' "$want" | norm) <(printf '%s\n' "$got" | norm) >/dev/null; then
    echo "FAIL: replay differs from $rec (line $ln)" >&2
    diff <(printf '%s\n' "$want" | norm) <(printf '%s\n' "$got" | norm) >&2 || true
    exit 1
  fi
  printf '%s\n' "$got" | norm
}

echo "=== Theorem E search (all four runs) ==="
L="$HERE/ext2_25k/fc_25k_exact.log"
check "$L" 1 "$W/fc_25k_sieve" sweep 11 0 89 "$THREADS"
check "$L" 2 "$W/fc_25k_sieve" sweep 9 10 97 "$THREADS"
check "$L" 3 "$W/fc_25k_sieve" single 8 125 "$THREADS"
check "$L" 4 "$W/fc_25k_sieve" single 7 125 "$THREADS"

echo "=== ext4a_twists search (not used in the paper) ==="
L="$HERE/ext4a_twists/twists_23_exact.log"
check "$L" 1 "$W/twists_23_search" scan both 13 0 137
check "$L" 2 "$W/twists_23_search" scan both 11 0 168
check "$L" 3 "$W/twists_23_search" scan both 13 0 177

echo "=== Independent Theorem D search at z = 700, 1821, 2000 ==="
python3 -B "$HERE/ext1_k11/indep_k11.py"
echo "=== Theorem D search, chunk 1 (1 <= z <= 2000) ==="
check "$HERE/ext1_k11/logs/chunk1_1_2000.log" all "$W/k11_sieve" scan 11 1 2000 "$THREADS"

if [[ "$MODE" == full ]]; then
  echo "=== Theorem D search, chunks 2-5 ==="
  check "$HERE/ext1_k11/logs/chunk2_2001_3500.log" all "$W/k11_sieve" scan 11 2001 3500 "$THREADS"
  check "$HERE/ext1_k11/logs/chunk3_3501_4200.log" all "$W/k11_sieve" scan 11 3501 4200 "$THREADS"
  check "$HERE/ext1_k11/logs/chunk4_4201_4680.log" all "$W/k11_sieve" scan 11 4201 4680 "$THREADS"
  check "$HERE/ext1_k11/logs/chunk5_4681_5055.log" all "$W/k11_sieve" scan 11 4681 5055 "$THREADS"
  echo "=== Independent Theorem D search at z = 3000, 5053 ==="
  python3 -B "$HERE/ext1_k11/indep_k11.py" 3000 5053
  echo "=== Theorem F search ==="
  check "$HERE/ext4b_full_sums/full_2_7_7_H95.log" all "$W/full_2_r_r" search 7 95 310000 750000 20 8 "$THREADS"
fi
echo "=== ALL REPLAY CHECKS PASSED ($MODE) ==="
