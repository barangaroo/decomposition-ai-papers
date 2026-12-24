#!/bin/sh
# Quick re-check of theorem f2_7:
#   R_{F_2}(D) >= 19 for every 7-dimensional division algebra D over F_2
#   (in particular R_{F_2}(F_{2^7}) >= 19; previous interval [18,22]).
#
# Usage (from the package root):   JOBS=2 sh verify/f2_7/quick.sh
# Env: JOBS (default 2) = threads / worker processes / parallel searches.
#      F2_7_PUNCT (default "01 00") = which of the 19 punctures of E0 the auditor's
#      independent search runs on (01,10,13 are C_A-type; the other 16 are C_B-type).
# Approx. cost at JOBS=2: ~3 CPU-minutes, ~2.5 min wall.
#
# What runs:
#   [search C++]   verify_f2_7_lb19_theorem: the FULL end-to-end proof (classification,
#                 all 35 MI sub-branches in two modes, Route 1 and Route 2). ~10 CPU-s.
#   [search py]    stdlib-Python re-implementation: Steps 1-2 (classification + mass
#                 formula), Steps 4-5 (both exclusion routes, from the shipped MI orbit
#                 list), Step 6 (positive controls F_4, F_8, F_32 + a 5D semifield).
#                 Step 3 (Python MI-pair exhaustion, ~5 CPU-min) is in full.sh.
#   [search PySAT] CaDiCaL 1.9.5 cross-check of the 35 MI sub-branches (needs PySAT; skipped
#                 with a SKIP line if PySAT is absent).
#   [audit]       auditor's own code: regenerate E0 and its 19 punctures from the extended
#                 Golay code, uniqueness of the [19,7,8] code (transitivity on 336 pairs),
#                 positive controls F_8 (rank 6) and F_16 (rank 9), and the symmetry-free MI
#                 search on a sample of punctures (all 19 are in full.sh).
cd "$(dirname "$0")" || exit 1
JOBS=${JOBS:-2}
export JOBS
PUNCT=${F2_7_PUNCT:-"01 00"}
PY=${PYTHON:-python3}
B=build
D=../../data/f2_7
mkdir -p "$B/py" "$B/inputs" "$B/logs"
FAILS=0
pass() { echo "PASS f2_7: $*"; }
fail() { echo "FAIL f2_7: $*"; FAILS=$((FAILS+1)); }
# has FILE PATTERN : fixed-string grep
has() { grep -F -q -- "$2" "$1"; }
T0=$(date +%s)

echo "== build"
CXX=${CXX:-c++}; CC=${CC:-cc}
echo "$CXX -std=c++20 -O3 -Wall -Wextra -pthread search/cpp/verify_f2_7_lb19_theorem.cpp -o $B/verify_f2_7_lb19_theorem"
$CXX -std=c++20 -O3 -Wall -Wextra -pthread search/cpp/verify_f2_7_lb19_theorem.cpp -o $B/verify_f2_7_lb19_theorem || fail "build verify_f2_7_lb19_theorem"
echo "$CC -O3 audit/mi_search.c -o $B/mi_search"
$CC -O3 audit/mi_search.c -o $B/mi_search || fail "build mi_search"

# ---------------------------------------------------------------- audit searches (background)
# Started first so they overlap with the short checks below; at most JOBS at a time.
echo "== audit: MI-partner search on punctures [$PUNCT] (background, $JOBS at a time, ~70 CPU-s each)"
(
  n=0
  for j in $PUNCT; do
    ./$B/mi_search $D/audit_inputs/f2_7_punct$j.txt > $B/logs/f2_7_punct$j.log 2>&1 &
    n=$((n+1))
    if [ "$n" -ge "$JOBS" ]; then wait; n=0; fi
  done
  wait
) &
BGPID=$!

# ---------------------------------------------------------------- search C++ full proof
echo "== search C++: full end-to-end verifier (JOBS=$JOBS threads)"
O=$B/cpp_verify.out
./$B/verify_f2_7_lb19_theorem > $O 2>&1; rc=$?
cat $O
if [ $rc -eq 0 ] && has $O "[STEP 1 PASS] Exact algebraic weight enumerator W(E)=1+78y^8+48y^12+y^16, B_1=B_2=0, B_3=1, B_4=20, K=RM(1,4)."; then
  pass "C++ step 1: W(E)=1+78y^8+48y^12+y^16 forced, B1=B2=0, K=RM(1,4)"
else fail "C++ step 1"; fi
if has $O "336/336 equiv, |Aut|=5,760" && has $O "C_A (|Aut|=1,920, distinct=3334569638400), C_B (|Aut|=360, distinct=17784371404800), sum=21118941043200"; then
  pass "C++ step 2: unique even [19,7,8]_2 (|Aut|=5760); exactly 2 classes of [18,7,7]_2; mass 18!/1920+18!/360=19!/5760=21118941043200"
else fail "C++ step 2 classification / mass formula"; fi
ok=1
for s in "(A,A)_Br0: raw_sols=576 (nodes_A=134840, nodes_B=298588)" \
         "(A,A)_Br1: raw_sols=0 (nodes_A=29364, nodes_B=247164)" \
         "(A,A)_Br2: raw_sols=0 (nodes_A=59902, nodes_B=317081)" \
         "(A,B)_Br0: raw_sols=0 (nodes_A=92450, nodes_B=343567)" \
         "(A,B)_Br1: raw_sols=0 (nodes_A=89893, nodes_B=300063)" \
         "(B,B)_Br0: raw_sols=0 (nodes_A=38177, nodes_B=331678)" \
         "(B,B)_Br1: raw_sols=0 (nodes_A=112633, nodes_B=672592)"; do
  has $O "$s" || ok=0
done
if [ $ok -eq 1 ] && has $O "[STEP 3 PASS]"; then
  pass "C++ step 3: all 35 MI sub-branches exhausted, 2 modes agree; 576 raw sols only in (A,A)_Br0 -> 3 orbits, 1440 MI cosets"
else fail "C++ step 3 MI pair enumeration"; fi
n0=$(grep -c "0 / 1440 compatible 3rd cosets" $O)
if [ "$n0" -eq 3 ] && has $O "[STEP 4 PASS]"; then
  pass "C++ step 4 (Route 1): 0/1440 compatible third codes for each of 3 MI orbits => no pairwise-MI triple"
else fail "C++ step 4 Route 1"; fi
if has $O "7D_sols(spec)=0 [21291 nodes], 7D_sols(wt>=7)=0 [119722 nodes]" && has $O "7D_sols(spec)=0 [25676 nodes], 7D_sols(wt>=7)=0 [119103 nodes]" \
   && has $O "7D_sols(spec)=0 [25257 nodes], 7D_sols(wt>=7)=0 [135691 nodes]" && has $O "[STEP 5 PASS]" && has $O "ALL VERIFICATION STEPS PASSED"; then
  pass "C++ step 5 (Route 2): 0 seven-dim subspaces in I(G1,G2) on all 3 orbits (planted-C_A positive control recovered)"
else fail "C++ step 5 Route 2"; fi

# ---------------------------------------------------------------- search Python
echo "== search Python (stdlib): steps 1-2, 4-5, 6"
export F2_7_OUT=$B/py
O=$B/py12.out
$PY -u search/py_verify/verify_step1_2_codes.py > $O 2>&1; rc=$?
tail -n 4 $O
if [ $rc -eq 0 ] && has $O "[DONE] Steps 1 & 2" && has $O "21118941043200" && has $O "3334569638400" && has $O "17784371404800"; then
  pass "Python steps 1-2: classification + mass formula (5760 / 1920 / 360) + 35-sub-branch stabilizer audit"
else fail "Python steps 1-2"; fi
O=$B/py45.out
$PY -u search/py_verify/verify_step4_5_exclusions.py > $O 2>&1; rc=$?
tail -n 3 $O
n0=$(grep -c "0 / 1,440 compatible 3rd cosets" $O)
if [ $rc -eq 0 ] && [ "$n0" -eq 3 ] && has $O "[STEP 4 PASS]" && has $O "[STEP 5 PASS] 0 / 3 orbits" && has $O "planted C_A recovered"; then
  pass "Python steps 4-5: Route 1 (0/1440 x3) and Route 2 (0 subspaces x3, planted control OK), from data/f2_7/verified_mi_orbits.json"
else fail "Python steps 4-5"; fi
O=$B/py6.out
$PY -u search/py_verify/verify_step6_positive_controls.py > $O 2>&1; rc=$?
tail -n 2 $O
if [ $rc -eq 0 ] && has $O "[STEP 6 PASS]" && has $O "recovered 200 valid 5D subspace(s)" && has $O "found_field=True, found_semifield=True"; then
  pass "Python step 6 positive controls: F_4 (rank 3), F_8 (rank 6), F_32 (rank 13: 200 5D subspaces incl. field and a non-assoc. semifield)"
else fail "Python step 6 positive controls"; fi

# ---------------------------------------------------------------- search PySAT cross-check
echo "== search PySAT/CaDiCaL 1.9.5 cross-check of the 35 MI sub-branches (~30 CPU-s)"
if $PY -c "from pysat.solvers import Cadical195" > /dev/null 2>&1; then
  O=$B/cadical.out
  $PY -u search/cpp/cross_check_cadical195.py > $O 2>&1; rc=$?
  tail -n 1 $O
  nok=$(grep -c "\[OK\]" $O); nsat=$(grep -c "SAT=True " $O)
  if [ $rc -eq 0 ] && [ "$nok" -eq 35 ] && [ "$nsat" -eq 5 ] && has $O "ALL 35/35 SUB-BRANCHES INDEPENDENTLY VERIFIED"; then
    pass "[needs PySAT] CaDiCaL 1.9.5 via pysat.solvers.Cadical195: 5/5 SAT in (A,A)_Br0, 30/30 UNSAT elsewhere"
  else fail "PySAT CaDiCaL cross-check"; fi
else
  echo "SKIP f2_7: PySAT cross-check (python-sat not installed; not needed for the proof)"
fi

# ---------------------------------------------------------------- auditor's own code
echo "== audit: regenerate inputs from the extended Golay code"
$PY audit/make_inputs.py $B/inputs > $B/make_inputs.log 2>&1; rc=$?
ok=1; [ $rc -eq 0 ] || ok=0
for f in $D/audit_inputs/*.txt; do cmp -s "$f" "$B/inputs/$(basename "$f")" || ok=0; done
na=$(grep -c "{0: 1, 7: 32, 8: 46, 11: 32, 12: 16, 16: 1}" $B/make_inputs.log)
nb=$(grep -c "{0: 1, 7: 33, 8: 45, 11: 30, 12: 18, 15: 1}" $B/make_inputs.log)
if [ $ok -eq 1 ] && [ "$na" -eq 3 ] && [ "$nb" -eq 16 ] && has $B/make_inputs.log "E0 weight distribution {0: 1, 8: 78, 12: 48, 16: 1}"; then
  pass "audit inputs regenerated identically; E0 = shortened G24, W=1+78y^8+48y^12+y^16; 3 C_A-type + 16 C_B-type punctures"
else fail "audit input regeneration"; fi

O=$B/bent_orbit.log
$PY audit/bent_orbit.py > $O 2>&1; rc=$?
cat $O
if [ $rc -eq 0 ] && has $O "bent cosets: 28" && has $O "ordered admissible pairs: 336" && has $O "orbit size of first pair under <AGL(4,2), S3>: 336 of 336"; then
  pass "audit uniqueness of even [19,7,8]_2: 28 bent cosets, 336 pairs, one orbit under AGL(4,2)xS3"
else fail "audit bent-orbit uniqueness"; fi

ctrl() { # name expected_partners expected_triples expected_div
  O=$B/logs/$1.log
  ./$B/mi_search $D/audit_inputs/$1.txt > $O 2>&1
  if has $O "MI partner codes C2 (dim $5, d>=$5): $2" && has $O "pairwise-MI triples with C1: $3" && has $O "(C3\\0 subset of I(G1,G2)): $4"; then
    pass "audit positive control $1: $2 MI partners, $3 MI triples, $4 division triples"
  else cat $O; fail "audit positive control $1"; fi
}
ctrl ctrl_f2_3 15 147 24 3
ctrl ctrl_f2_4 314 17454 940 4

echo "== audit: waiting for puncture searches"
wait $BGPID
for j in $PUNCT; do
  O=$B/logs/f2_7_punct$j.log
  cat $O
  case $j in 01|10|13) exp=1440 ;; *) exp=0 ;; esac
  if has $O "MI partner codes C2 (dim 7, d>=7): $exp" && has $O "pairwise-MI triples with C1: 0" && has $O "(C3\\0 subset of I(G1,G2)): 0"; then
    pass "audit symmetry-free search, C1 = puncture $j of E0: $exp MI partners, 0 MI triples, 0 division triples"
  else fail "audit search on puncture $j"; fi
done

T1=$(date +%s)
echo "== quick.sh f2_7 finished in $((T1-T0)) s wall (JOBS=$JOBS), failures: $FAILS"
[ "$FAILS" -eq 0 ]
