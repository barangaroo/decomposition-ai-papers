#!/usr/bin/env bash
# Reproducible build, self-test, cross-check, and chunked replay script for
# Theorem D: positive primitive x^2 + y^3 = z^11 (1 <= z <= 5055, strictly exceeding
# Target_1_k11.z_pos_max = 5053 in extensions/covers_ext/certified_ext.json).
set -euo pipefail
cd "$(dirname "$0")"

MODE="${1:-verify}"
THREADS="${2:-16}"

clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread k11_sieve.cpp -o k11_sieve
clang++ -std=c++17 -O2 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread k11_sieve.cpp -o k11_sieve_ubsan

./k11_sieve_ubsan selftest
python3 crosscheck_k11.py

if [[ "$MODE" == "verify" ]]; then
    shasum -a 256 -c SHA256SUMS
    echo "[OK] Build, UBSan selftest, crosscheck_k11.py, and SHA256SUMS verified."
    echo "To re-execute the full 1 <= z <= 5055 sweep (about 54 min on 16 threads), run: bash replay.sh full [threads]"
    exit 0
fi

if [[ "$MODE" == "full" ]]; then
    mkdir -p logs
    ./k11_sieve scan 11 1    2000 "$THREADS" | tee logs/chunk1_1_2000.log
    ./k11_sieve scan 11 2001 3500 "$THREADS" | tee logs/chunk2_2001_3500.log
    ./k11_sieve scan 11 3501 4200 "$THREADS" | tee logs/chunk3_3501_4200.log
    ./k11_sieve scan 11 4201 4680 "$THREADS" | tee logs/chunk4_4201_4680.log
    ./k11_sieve scan 11 4681 5055 "$THREADS" | tee logs/chunk5_4681_5055.log
    exit 0
fi

echo "Usage: $0 [verify|full] [threads]" >&2
exit 2
