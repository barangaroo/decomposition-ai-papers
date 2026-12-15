#!/bin/bash
# Builds the search programs and runs every exhaustive search of Table 5.
# Output: ../logs/searches.log (main program, read by local_nf.py) and ../logs/indep_q3.log.
# About 25 minutes on 16 threads (Apple M5 Max). Usage: bash run_searches.sh [threads]
set -euo pipefail
cd "$(dirname "$0")"
T="${1:-16}"
trap 'rm -f nf_power_search indep_q3' EXIT   # remove the compiled binaries on exit (the logs below are rewritten, with new timings)
clang++ -std=c++17 -O3 -Wall -Wextra -Werror -pthread nf_power_search.cpp -o nf_power_search
cc -O3 -std=c11 -Wall -Wextra -Werror -pthread indep_q3.c -o indep_q3
./nf_power_search selftest
python3 crosscheck_qi.py
{
  ./nf_power_search beal qi 6 62 "$T"
  ./nf_power_search catalan qi 5 91
  ./nf_power_search beal q2 6 69 "$T"
  ./nf_power_search catalan q2 5 101
  ./nf_power_search beal q7 6 67 "$T"
  ./nf_power_search catalan q7 5 106
  ./nf_power_search beal q3 6 115 "$T"
} > ../logs/searches.log
grep '^mode=' ../logs/searches.log
./indep_q3 115 6 "$T" > ../logs/indep_q3.log 2>&1
cat ../logs/indep_q3.log
echo "ALL SEARCHES COMPLETED"
