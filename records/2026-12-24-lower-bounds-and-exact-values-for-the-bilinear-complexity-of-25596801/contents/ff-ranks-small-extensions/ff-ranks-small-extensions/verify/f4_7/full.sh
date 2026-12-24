#!/bin/sh
# full.sh -- commands for the FULL re-verification of Theorem f4_7
#   (R_{F4}(D) >= 16 for every 7-dimensional division algebra D over F_4).
# Documentation only: this file is meant to be read, or run section by section, NOT executed by
# quick.sh. CPU times below are the ones recorded in the original runs (Apple Silicon, shared machine);
# "wall @t threads" is what the original log reports.
#
# Run from verify/f4_7 (paths are relative to it):   cd verify/f4_7 && sh full.sh
# Data: ../../data/f4_7 ; outputs: build/ . Thread / worker counts: env JOBS (originals used 3-4).
set -e
cd "$(dirname "$0")"
JOBS=${JOBS:-4}; export JOBS
PY=${PYTHON:-python3}
D=../../data/f4_7
export F47_DATA=$D/search F47_OUT=build/search
mkdir -p build/bin build/search build/logs

CXXF="-std=c++20 -O3 -Wall -Wextra -Werror -pthread"
for p in phase0_bounds_and_bch classify_full_15_7_7 classify_probe_15_7_7 check_15_7_7_structure \
         check_classes_details enum_mi_pairs_15_7_7 check_3mode_and_trilinear_15_7_7 \
         verify_trilinear_15_7_7 audit_target_d_proof; do
  ${CXX:-c++} $CXXF search/cpp/$p.cpp -o build/bin/$p
done
for p in round1/enum_normalized round1/sieve round1/mi_search step4/mi step4/mi_fc; do
  ${CC:-cc} -O3 audit/$p.c -o build/bin/$(basename $p) -lpthread
done

# ===================================================================================================
# 1. Search C++ pipeline (originally ~42 s wall @4 threads in total; auditor rerun @3 threads: ~4 min)
# ===================================================================================================
build/bin/phase0_bounds_and_bch                 # < 1 s
build/bin/classify_full_15_7_7                  # 2.4-9.6 s (1 thread)
build/bin/classify_probe_15_7_7                 # semilinear probe, 802 raw matrices, < 1 s
build/bin/check_15_7_7_structure                # < 1 s; writes build/search/classes_15_7_7.txt
build/bin/check_classes_details                 # < 1 s
build/bin/enum_mi_pairs_15_7_7                  # ALL 10 pairs, 1,472,474,416 nodes:
                                                #   38.4 s wall @4 threads (search); 190 s wall,
                                                #   249 s CPU @3 threads (auditor rerun, loaded machine)
                                                #   writes build/search/mi_pair_orbits_15_7_7.txt
                                                #   (compare with $D/search/mi_pair_orbits_15_7_7.txt)
build/bin/check_3mode_and_trilinear_15_7_7      # < 1 s
build/bin/verify_trilinear_15_7_7               # 32 x 3^14 scalings: 0.9-2.5 s wall @4 threads
build/bin/audit_target_d_proof                  # no-bad6 (M3,M3)+(M1,M1): 37.8 s wall, 70 s CPU @3 threads

# ===================================================================================================
# 2. Search Python stdlib pipeline
# ===================================================================================================
$PY search/py/step1_bounds_and_classify.py       # 53-67 s (1 process)
$PY search/py/step2_verify_mi_pairs.py           # ALL 10 pairs + no-bad6: 385.6 s wall @4 workers (search),
                                                #   291 s wall @3 workers (auditor); writes build/search/mi_pairs_15_7_7.json
# re-run step 3 and the cross-check on the FRESHLY generated artefacts in build/search
F47_DATA=build/search $PY search/py/step3_verify_3mode_and_trilinear.py   # 2.3-8.3 s
$PY search/py/step4_positive_controls.py                                  # 0.2 s
F47_DATA=build/search $PY search/py/cross_check_cpp_and_ast.py             # < 1 s

# ===================================================================================================
# 3. Auditor, round 1 (independent code; see logs/audit_f4_7.md)
# ===================================================================================================
build/bin/enum_normalized                       # 33 s CPU: 150336 sets = 18,040,320 normalized matrices
mkdir -p build/r1 && cd build/r1
$PY ../../audit/round1/classes_check.py ../../$D/audit/classes.json      # 176 s CPU; writes paut_semi_M_*.json
$PY ../../audit/round1/expand_X.py ../../$D/audit/classes.json ../../$D/search/mi_pairs_15_7_7.json  # 3 s
$PY ../../audit/round1/threemode.py ../../$D/audit/classes.json sieve_inputs   # 131 s CPU (both classes):
                                                #   1176 + 216000 valid pairs, 3 + 5 gauge orbits,
                                                #   192 sieve inputs (32 reps + 160 random gauge checks)
for f in sieve_inputs/*.txt; do ../bin/sieve $f; done > sieve_all.log   # 192 x ~1.6 s = ~5 CPU-min
grep -c 'sieve_survivors=0 exact_division_survivors=0' sieve_all.log    # expect 192
for s in 1 2 3; do $PY ../../audit/round1/posctl_gen.py $s > f64_$s.txt; ../bin/sieve f64_$s.txt; done  # < 1 s
# (round1/mi_search.c is the auditor's first, unfinished full-S_15 search without symmetry breaking;
#  it was stopped for time and is superseded by step4/mi.c. Shipped for completeness only.)
cd ../..

# ===================================================================================================
# 4. Auditor, step 4: independent exact 2-mode MI search, all 16 ORDERED pairs (see logs/audit_f4_7_step4.md)
#    total ~1 h CPU single-threaded; per pair 19 s (|G_a|=120) to 6 min (|G_a|=8), see logs/f4_7/
# ===================================================================================================
mkdir -p build/s4/raw build/s4/X && cd build/s4
$PY ../../audit/step4/prep.py ../../$D/audit/classes.txt 7 tables15.txt          # < 1 s
for a in 0 1 2 3; do ../bin/mi aut tables15.txt $a aut$a.txt; done             # |G| = 14 60 8 120
for a in 0 1 2 3; do for b in 0 1 2 3; do
  ../bin/mi mi tables15.txt $a $b 1 0 raw/sol_$a$b.txt aut$a.txt               # 19-360 s each
done; done
$PY ../../audit/step4/expand_verify.py ../../$D/audit/classes.txt 7 0 0 aut0.txt X/X_00.txt raw/sol_00.txt  # 252
$PY ../../audit/step4/expand_verify.py ../../$D/audit/classes.txt 7 1 1 aut1.txt X/X_11.txt raw/sol_11.txt  # 7920
cmp X/X_00.txt ../../$D/audit/mine_X0.txt && cmp X/X_11.txt ../../$D/audit/mine_X1.txt
# No-symmetry rerun of (M1,M1), split over 2 cores: ~20 min wall per core, 6.75e9 nodes, 3983+3937 = 7920
../bin/mi nosym tables15.txt 1 1 2 0 nosym_11_p0.txt &
../bin/mi nosym tables15.txt 1 1 2 1 nosym_11_p1.txt &
wait
sort nosym_11_p0.txt nosym_11_p1.txt | cmp - X/X_11.txt
# Lemma-vs-definition agreement test (expects ../mine/classes.txt, tables15.txt, X/X_00.txt, X/X_11.txt):
mkdir -p ../mine && cp ../../$D/audit/classes.txt ../mine/classes.txt
$PY ../../audit/step4/lemma_check.py                                           # minutes; 100% agreement
# End-to-end: feed the step-4 lists into the round-1 3-mode reduction + sieve
mkdir -p e2e && cp X/X_00.txt e2e/mine_X0.txt && cp X/X_11.txt e2e/mine_X1.txt && cp ../r1/paut_semi_M_*.json e2e/
cd e2e && $PY ../../../audit/round1/threemode.py ../../../$D/audit/classes.json sieve_inputs && cd ..
for f in e2e/sieve_inputs/*.txt; do cmp $f ../../$D/audit/sieve_inputs/$(basename $f); done   # byte-identical
cd ../..
# Positive control on S_8 (rank-8 algorithm for F_{4^4}) -- as in quick.sh check s4_posctl.
# SAT route (needs PySAT; sat_cubes.py also needs drat-trim, env DRAT_TRIM):
#   python3 audit/step4/sat_mi.py <codes> 4 0 1 sat.txt          (CaDiCaL 1.5.3 backend, 0.3 s on S_8)
#   python3 audit/step4/sat_cubes.py <codes> 4 0 1 cubes_out      (CaDiCaL 1.9.5 + DRAT, 56/56 cubes VERIFIED on S_8)
#   On length 15 the SAT route did not finish (single depth-2 cube > 15 min); no DRAT certificate exists.
