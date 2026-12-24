#!/bin/sh
# QUICK checks for Theorem f4_5: R_{F4}(D) >= 11 for every 5-dimensional division algebra D over F4.
# Run from the package root:  sh verify/f4_5/quick.sh      (env JOBS = threads, default 2)
# About 6 CPU-minutes. The full runs are listed in verify/f4_5/full.sh.
cd "$(dirname "$0")" || exit 1
JOBS=${JOBS:-2}
PY=${PYTHON:-python3}
D=../../data/f4_5
B=build
FAILS=0
pass() { echo "PASS f4_5: $1"; }
fail() { echo "FAIL f4_5: $1"; FAILS=$((FAILS+1)); }
check() { # check "<what>" <file> <fixed string>...
  what=$1; f=$2; shift 2; ok=1
  for s in "$@"; do grep -F -q -- "$s" "$f" || { ok=0; echo "  missing in $f: $s"; }; done
  if [ $ok = 1 ]; then pass "$what"; else fail "$what"; fi
}
rm -rf $B; mkdir -p $B/cls $B/py
cp search/py_verify/*.py $B/py/

echo "== build"
set -x
c++ -std=c++20 -O3 -Wall -Wextra -pthread search/cpp/classify_and_orbits.cpp -o $B/classify_and_orbits || FAILS=$((FAILS+1))
c++ -std=c++20 -O3 -Wall -Wextra -pthread search/cpp/exhaustive_search.cpp -o $B/exhaustive_search || FAILS=$((FAILS+1))
cc -O2 -DQ=4 audit/pairs.c -o $B/pairs4 || FAILS=$((FAILS+1))
cc -O2 -DQ=3 audit/pairs.c -o $B/pairs3 || FAILS=$((FAILS+1))
cc -O2 -DQ=4 audit/classify.c -o $B/classify4 || FAILS=$((FAILS+1))
set +x

echo "== search: classification and MI pair orbits (C++)"
./$B/classify_and_orbits $B/cls > $B/cls.log 2>&1
check "C++ classification: 4 classes, 28318 unordered MI pair orbits, all assertions" $B/cls.log "[ALL ASSERTIONS PASSED]" "28318"
same=1
for f in classes.json summary.txt mi_pair_orbits_ordered.txt mi_pair_orbits_unordered.txt; do
  cmp -s $B/cls/$f $D/search/$f || { same=0; echo "  differs: $f"; }
done
[ $same = 1 ] && pass "regenerated class list and orbit files are byte-identical to data/f4_5/search" || fail "regenerated class/orbit files differ"

echo "== search: exhaustive C3 search on every 20th orbit (C++), with self-tests and positive controls"
./$B/exhaustive_search --threads $JOBS --orbits $D/search/mi_pair_orbits_unordered.txt \
   --report $B/exh_report.txt --stride 20 --cross-check 5 > $B/exh.log 2>&1
check "C++ self-tests, F_{4^3} and F_{4^4} positive controls, orbit file audit (561272 ordered MI cosets)" $B/exh.log \
   "[OK] All core self-tests PASSED" "[OK] Positive controls PASSED" "total ordered MI cosets=561272 (EXACT MATCH)" \
   "5/5 orbits agree 100%"
check "C++ search on 1416 sampled orbits (all 10 class pairs): 0 survivors" $B/exh.log "Total surviving orbits : 0 / 1416"

echo "== search: Python stdlib verifiers"
( cd $B/py && $PY positive_control.py > ../py_posctl.log 2>&1 ) && \
  check "Python positive controls (F_{4^3} at length 6, F_{4^4} at rank 8)" $B/py_posctl.log "[ALL POSITIVE CONTROLS PASSED]" || fail "positive_control.py exit status"
( cd $B/py && $PY classify_10_5_5_independent.py > ../py_cls.log 2>&1 ) && \
  check "Python independent classification: 4 monomial = 4 semilinear classes" $B/py_cls.log \
   "Total EXACT monomial classes:   4" "Total EXACT semilinear classes: 4" "distinct_codes=17,856,417,600" "distinct_codes=8,928,208,800" \
  || fail "classify_10_5_5_independent.py exit status"
( cd $B/py && $PY verify_10_5_5_deep.py > ../py_deep.log 2>&1 ) && pass "Python deep classification audit (exit 0)" || fail "verify_10_5_5_deep.py"
( cd $B/py && F45_DATA=../../$D/search $PY audit_classifier_orbits.py > ../py_orbits.log 2>&1 ) && \
  check "Python audit of the C++ class list and all MI pair orbits" $B/py_orbits.log "[ALL CODE-CLASSIFIER AUDITS PASSED" \
  || fail "audit_classifier_orbits.py"
( cd $B/py && F45_DATA=../../$D/search $PY verify_phase2_independent.py --workers $JOBS --stride 100 --save ../p2.json > ../py_p2.log 2>&1 ) && \
  check "Python independent C3 search on every 100th orbit: 284 orbits, 0 survivors" $B/py_p2.log "Checked 284 orbits" "survivors=0" \
  || fail "verify_phase2_independent.py"

echo "== auditor: own classification count (2 of 18 parts) and mass formula"
./$B/classify4 count 0 18 > $B/cnt0.log 2>&1
./$B/classify4 count 17 18 > $B/cnt17.log 2>&1
cmp -s $B/cnt0.log ../../logs/f4_5/audit/count/count_q4_part0.log && cmp -s $B/cnt17.log ../../logs/f4_5/audit/count/count_q4_part17.log \
  && pass "auditor classify4 count parts 0 and 17 reproduce the shipped logs" || fail "auditor classify4 count parts"
$PY - ../../logs/f4_5/audit/count > $B/mass.log 2>&1 <<'EOF'
import sys, glob, re, math
tot = 0; parts = 0
for f in glob.glob(sys.argv[1] + "/count_q4_part*.log"):
    m = re.search(r"weighted=(\d+)", open(f).read()); tot += int(m[1]); parts += 1
mass = sum(math.factorial(10) * 3**9 // pa * (252 - s5) // 252 for pa, s5 in [(4, 30), (5, 30), (5, 31), (8, 32)])
print("parts", parts, "enumerated", tot, "mass", mass)
assert parts == 18 and tot == mass == 48637480320
print("MASS OK")
EOF
check "mass formula over 4 classes = 48,637,480,320 systematic generator matrices = sum of the 18 count logs" $B/mass.log "MASS OK"

echo "== auditor: F_3 positive control, planted test, one F_4 search job"
( cd $B && ./pairs3 ../$D/audit/aut_q3.txt 0 0 0 1 > q3.log 2>&1 )
check "auditor search over F_3 finds all 1752 rank-10 solutions" $B/q3.log "total_solutions=1752" "selftest_fail=0"
cmp -s $B/sol_q3_0_0_p0_alt0.txt $D/audit/sol_q3_0_0_p0_alt0.txt && pass "F_3 solution file byte-identical to the audited one" || fail "F_3 solution file differs"
$PY audit/verify_f3_solutions.py $D/audit/aut_q3.txt $B/sol_q3_0_0_p0_alt0.txt > $B/f3check.log 2>&1
check "independent Python check: all 1752 F_3 solutions are division algebras (spread_bad=0)" $B/f3check.log "checked 1752 solutions"
grep -q "spread_bad=[1-9]" $B/f3check.log && fail "some F_3 solution has spread_bad>0" || true
./$B/pairs4 plant 20 70 0 0 > $B/plant.log 2>&1
check "planted-subspace test 20/20" $B/plant.log "planted found 20/20, all reported solutions valid=1"
( cd $B && ./pairs4 ../$D/audit/aut_q4.txt 3 3 0 6 > q4_33_p0.log 2>&1 )
check "auditor F_4 search, pair (3,3) part 0/6: header counts and 0 solutions" $B/q4_33_p0.log \
  "MI_sigma=151360 MI_cosets=18920 (=MI_sigma/|A_b|: ok) mon_orbits=2378 orbits_used=1314" \
  "orbits_searched=219 total_solutions=0" "nodes=8567693 selftest_fail=0"

echo "== auditor: summary of all 60 original job logs"
( cd ../../logs/f4_5/audit && $PY ../../../verify/f4_5/audit/summarize.py ) > $B/summary.log 2>&1
check "60 auditor job logs: 55715 cases, 0 solutions, header counts match the search" $B/summary.log \
  "searched 55715 solutions 0" "ordered MI cosets total 561272" "all header counts match search: True"

echo "== f4_5: $FAILS failure(s)"
[ $FAILS = 0 ]
