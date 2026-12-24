#!/bin/sh
# [package copy] Solve one pair with the SAT encoding (sat_pair.py; the phase-1 CNFs were produced by
# sat_pair_v1_used_for_91_pairs.py, which gives the identical CNF for 8 = 8 dims), write CNF + DRAT proof
# into ./cnf, check with drat-trim, gzip.  Usage (from any work dir): sh one_pair.sh A B
# Env: DRAT_TRIM (default drat-trim), PY (default python3).
H=$(cd "$(dirname "$0")" && pwd)
DT=${DRAT_TRIM:-drat-trim}; PY=${PY:-python3}
a=$1; b=$2; mkdir -p cnf
r=$(timeout 3000 $PY "$H/sat_pair_v1_used_for_91_pairs.py" $a $b --out cnf 2>&1 | grep SATPAIR || echo "SATPAIR A=$a B=$b result=TIMEOUT_OR_ERROR")
v=""
case "$r" in
  *result=UNSAT*)
    v=$($DT cnf/pair_${a}_${b}.cnf cnf/pair_${a}_${b}.drat -t 20000 2>&1 | tr "\r" "\n" | grep -E "^s |verification time" | tr '\n' ' ')
    gzip -f cnf/pair_${a}_${b}.cnf cnf/pair_${a}_${b}.drat ;;
  *result=SAT*) gzip -f cnf/pair_${a}_${b}.cnf ;;
esac
echo "${r%% pi=*} | DRAT: $v"
