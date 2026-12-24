#!/bin/sh
# Full runs for theorem f2_7: R_{F_2}(D) >= 19 for every 7-dim division algebra D over F_2.
# Usage (from the package root):   JOBS=2 sh verify/f2_7/full.sh
# Total cost: ~45 CPU-min (dominated by the auditor's 19 punctured-code searches, ~70 CPU-s
# each, and the Python MI-pair exhaustion, ~5-10 CPU-min). quick.sh already runs the complete
# C++ proof; this script adds the Python Step 3, all 19 audit searches and the auxiliary
# C++ cross-checks. Original timings are given in the comments (Apple-silicon Mac).
# Must NOT be compiled with -DNDEBUG: the search verifiers check their results with assert().
cd "$(dirname "$0")" || exit 1
JOBS=${JOBS:-2}
export JOBS
PY=${PYTHON:-python3}
B=build
D=../../data/f2_7
mkdir -p "$B/py" "$B/inputs" "$B/logs"
export F2_7_OUT=$B/py
set -e
CXX=${CXX:-c++}; CC=${CC:-cc}

# ---- 1. Search C++ verifiers ------------------------------------------------------------
# verify_f2_7_lb19_theorem: whole proof end to end (Steps 1-5). Original run: 8.4 s wall on 4
#   threads; audit rerun on 3 threads: 12.3 s wall / 15.3 CPU-s; this bundle, 2 threads: ~8 s.
# classify_19_7_8: standalone [19,7,8]/[18,7,7] classifier + orbit-stabilizer check (~6 CPU-s).
# exhaust_all_mi_pairs: standalone 35-sub-branch MI-pair exhaustion (uses 4 threads,
#   hard-coded; ~2 CPU-s; search run: 328 ms wall).
# check_br0_exact_and_3mode: dedicated (A,A)_Br0 exhaustion + 3-mode check (~1 CPU-s).
# probe_barrier4b_spread: Route-2 spread-set search self-test, planted positive control and a
#   100-orbit benchmark (~2 CPU-s).
# analyze_duals_and_mi: dual-code / AG(2,4) geometry analysis (auxiliary, ~3 CPU-s).
for f in verify_f2_7_lb19_theorem classify_19_7_8 exhaust_all_mi_pairs check_br0_exact_and_3mode \
         probe_barrier4b_spread analyze_duals_and_mi; do
  echo "$CXX -std=c++20 -O3 -Wall -Wextra -pthread search/cpp/$f.cpp -o $B/$f"
  $CXX -std=c++20 -O3 -Wall -Wextra -pthread search/cpp/$f.cpp -o $B/$f
  ./$B/$f | tee $B/$f.out
done

# ---- 2. Search Python stdlib suite (all 4 stages) -----------------------------------------
# Original run: 131.6 s wall on 4 workers. Audit rerun (3 workers, shared CPU): 310 s wall, of which
# Step 3 = 287 s (Mode A 43 s + Mode B 205 s). Steps 1-2 ~4-6 s, Steps 4-5 ~8-16 s, Step 6 <1 s.
# Step 3 writes build/py/verified_mi_orbits.json; we then re-run Steps 4-5 on that fresh file
# and compare its orbit list with the shipped data/f2_7/verified_mi_orbits.json.
$PY -u search/py_verify/run_all_py_verify.py | tee $B/py_all.out
F2_7_ORBITS=$B/py/verified_mi_orbits.json $PY -u search/py_verify/verify_step4_5_exclusions.py | tee $B/py45_fresh.out
$PY -c "import json,sys; a=json.load(open(sys.argv[1]))['orbits']; b=json.load(open(sys.argv[2]))['orbits']; assert a==b; print('fresh MI orbit list == shipped data/f2_7/verified_mi_orbits.json')" \
    $B/py/verified_mi_orbits.json $D/verified_mi_orbits.json

# ---- 3. PySAT / CaDiCaL 1.9.5 cross-check of the 35 MI sub-branches (needs python-sat) -----
# Original run: 32 s; this bundle ~30 CPU-s.
$PY -u search/cpp/cross_check_cadical195.py | tee $B/cadical.out

# ---- 4. Auditor's independent code ---------------------------------------------------------
echo "$CC -O3 audit/mi_search.c -o $B/mi_search"
$CC -O3 audit/mi_search.c -o $B/mi_search
$PY audit/make_inputs.py $B/inputs | tee $B/make_inputs.log
for f in $D/audit_inputs/*.txt; do cmp "$f" "$B/inputs/$(basename "$f")"; done
$PY audit/bent_orbit.py | tee $B/bent_orbit.log
./$B/mi_search $D/audit_inputs/ctrl_f2_3.txt | tee $B/logs/ctrl_f2_3.log
./$B/mi_search $D/audit_inputs/ctrl_f2_4.txt | tee $B/logs/ctrl_f2_4.log
# All 19 punctures of E0 as C1 (symmetry-free search). Each ~2.4-2.6e7 nodes, ~70 CPU-s here
# (audit: ~2 min each). Expected: punctures 01,10,13 -> 1440 partners; others -> 0; all 0 triples.
# Total ~22 CPU-min; JOBS run in parallel.
ls $D/audit_inputs/f2_7_punct*.txt | xargs -P "$JOBS" -I{} sh -c './'"$B"'/mi_search {} > '"$B"'/logs/$(basename {} .txt).log'
for f in $B/logs/f2_7_punct*.log; do
  printf '%s ' "$(basename "$f")"; grep -E "MI partner codes|pairwise-MI triples|division condition" "$f" | sed 's/.*: //' | tr '\n' ' '; echo
done | tee $B/audit_summary.txt
awk '{ want = ($1 ~ /punct(01|10|13)\.log/) ? 1440 : 0; if ($2 != want || $3 != 0 || $4 != 0) bad++; n++ }
     END { if (n == 19 && bad == 0) { print "PASS f2_7: audit search on all 19 punctures: 1440 partners on each of the 3 C_A-type, 0 on the 16 C_B-type, 0 MI triples"; exit 0 }
           print "FAIL f2_7: audit search summary"; exit 1 }' $B/audit_summary.txt
