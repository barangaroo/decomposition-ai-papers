#!/bin/sh
# Re-verify every certificate in certs/ with covcheck.c.  Usage: sh verify.sh
# Set OMP_NUM_THREADS to use more cores (default here: 1).
set -e
cd "$(dirname "$0")"
BIN=$(mktemp -d)/covcheck
gcc -O2 -fopenmp -o "$BIN" covcheck.c 2>/dev/null || gcc -O2 -o "$BIN" covcheck.c
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-1}
fail=0
check() { "$BIN" "$@" || fail=1; }
#     file                                       N   M    R
check certs/K30_R10_M112.txt                     30  112  10
check certs/covering-code-2-30-10-upper-112.yml  30  112  10
check certs/K20_R6_M48_seed_dkrotov.txt          20  48   6
check certs/K22_R7_M48.txt                       22  48   7
check certs/K24_R8_M48.txt                       24  48   8
check certs/K26_R9_M48.txt                       26  48   9
check certs/K28_R10_M48.txt                      28  48   10
rm -rf "$(dirname "$BIN")"
if [ $fail -eq 0 ]; then echo "ALL CHECKS PASS"; else echo "SOME CHECK FAILED"; exit 1; fi
