#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

LOG="verify_log.txt"
: > "$LOG"

echo "=== MDS Arc Classification & Characteristic-3 Boundary Verification ===" | tee -a "$LOG"
echo "Date (UTC): $(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee -a "$LOG"
echo "Compiler: $(cc --version | head -n 1)" | tee -a "$LOG"
echo "Python: $(python3 --version)" | tee -a "$LOG"
echo "" | tee -a "$LOG"

echo "--- 1. Compiling C99 exact GF(27) exhaustive verifier ---" | tee -a "$LOG"
cc -O3 -std=c99 -Wall -Wextra -Werror cert_pg4_27_exhaustive.c -o cert_pg4_27_exhaustive
echo "Compiled cert_pg4_27_exhaustive cleanly (-Wall -Wextra -Werror)." | tee -a "$LOG"
echo "" | tee -a "$LOG"

echo "--- 2. Running C99 PG(4,27) full projective sweep (551,881 points) ---" | tee -a "$LOG"
t0=$(python3 -c 'import time; print(f"{time.time():.6f}")')
./cert_pg4_27_exhaustive | tee -a "$LOG"
t1=$(python3 -c 'import time; print(f"{time.time():.6f}")')
python3 -c "print(f'C99 runtime: {${t1} - ${t0}:.2f}s')" | tee -a "$LOG"
echo "" | tee -a "$LOG"

echo "--- 3. Running Python standard-library exact verification suite ---" | tee -a "$LOG"
t2=$(python3 -c 'import time; print(f"{time.time():.6f}")')
python3 -u cert_mds_classify.py | tee -a "$LOG"
t3=$(python3 -c 'import time; print(f"{time.time():.6f}")')
python3 -c "print(f'Python runtime: {${t3} - ${t2}:.2f}s')" | tee -a "$LOG"
echo "" | tee -a "$LOG"

echo "--- 4. Running 7 non-vacuity mutation tests (each MUST exit non-zero) ---" | tee -a "$LOG"
mut_count=0

if ./cert_pg4_27_exhaustive --mutate >/dev/null 2>&1; then
    echo "ERROR: C99 mutation unexpectedly succeeded!" | tee -a "$LOG"
    exit 1
else
    echo "  Mutation 1/7 (c99_pg4_27_corank): rejected as expected (exit != 0)." | tee -a "$LOG"
    mut_count=$((mut_count + 1))
fi

for mut in p3_k4_n1 poly_M_ABC nrc_label c_s glynn_eta glynn_corank; do
    if python3 cert_mds_classify.py --mutate "$mut" >/dev/null 2>&1; then
        echo "ERROR: Python mutation $mut unexpectedly succeeded!" | tee -a "$LOG"
        exit 1
    else
        mut_count=$((mut_count + 1))
        echo "  Mutation ${mut_count}/7 (py_${mut}): rejected as expected (exit != 0)." | tee -a "$LOG"
    fi
done

echo "" | tee -a "$LOG"
echo "ALL_VERIFICATIONS_AND_${mut_count}_MUTATIONS_COMPLETE." | tee -a "$LOG"

# Remove the compiled binary and Python cache after the run.
rm -f cert_pg4_27_exhaustive
rm -rf __pycache__

echo "" | tee -a "$LOG"
echo "--- SHA-256 digests of certification sources ---" | tee -a "$LOG"
shasum -a 256 cert_pg4_27_exhaustive.c cert_mds_classify.py reproduce.sh | tee -a "$LOG"
