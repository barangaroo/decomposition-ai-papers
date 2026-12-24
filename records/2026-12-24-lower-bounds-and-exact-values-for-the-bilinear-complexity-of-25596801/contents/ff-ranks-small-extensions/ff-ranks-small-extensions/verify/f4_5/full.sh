#!/bin/sh
# FULL runs for Theorem f4_5 (not run by run_all.sh QUICK mode). Run from the package root:
#   sh verify/f4_5/full.sh            (env JOBS = threads, default 8)
# Original timings are given in the comments (machines were shared, so CPU times are approximate).
cd "$(dirname "$0")" || exit 1
JOBS=${JOBS:-8}
PY=${PYTHON:-python3}
D=../../data/f4_5
B=build
mkdir -p $B/cls $B/py $B/audit
cp search/py_verify/*.py $B/py/
c++ -std=c++20 -O3 -Wall -Wextra -pthread search/cpp/classify_and_orbits.cpp -o $B/classify_and_orbits
c++ -std=c++20 -O3 -Wall -Wextra -pthread search/cpp/exhaustive_search.cpp -o $B/exhaustive_search
cc -O2 -DQ=4 audit/pairs.c -o $B/pairs4
cc -O2 -DQ=4 audit/classify.c -o $B/classify4

# 1. Search classification and MI pair orbits: a few seconds.
./$B/classify_and_orbits $B/cls

# 2. Search exhaustive search over all 28,318 unordered MI pair orbits.
#    Original: 464 s wall on 18 threads (about 2.3 CPU-hours). Expect "0 / 28318" survivors.
./$B/exhaustive_search --threads $JOBS --orbits $D/search/mi_pair_orbits_unordered.txt \
   --report $B/exhaustion_report.txt --cross-check 20

# 3. Search Python stdlib search over all 28,318 orbits.
#    Original: 3,120 s wall on 18 workers (about 15 CPU-hours).
( cd $B/py && F45_DATA=../../$D/search $PY verify_phase2_independent.py --workers $JOBS --save ../python_full_exhaustion_report.json )

# 4. Auditor's classification count: 18 parts, about 43 s each (about 13 CPU-minutes).
#    The weighted total must be 48,637,480,320 (the mass formula over the four classes).
for p in $(seq 0 17); do ./$B/classify4 count $p 18 > $B/audit/count_q4_part$p.log; done
cat $B/audit/count_q4_part*.log | awk '{for(i=1;i<=NF;i++) if($i ~ /^weighted=/){split($i,a,"="); s+=a[2]}} END {print "weighted total", s}'

# 5. Auditor's independent search: 10 class pairs x 6 parts = 60 jobs.
#    Original: 18,445 CPU-s (about 5.1 CPU-hours). Every job must report total_solutions=0.
( cd $B/audit && cat ../../$D/audit/jobs.txt | xargs -P $JOBS -L 1 sh -c \
   '/usr/bin/time -p ../pairs4 ../../'"$D"'/audit/aut_q4.txt $0 $1 $2 6 > run_q4_$0_$1_p$2.log 2>&1' )
( cd $B/audit && $PY ../../audit/summarize.py )
