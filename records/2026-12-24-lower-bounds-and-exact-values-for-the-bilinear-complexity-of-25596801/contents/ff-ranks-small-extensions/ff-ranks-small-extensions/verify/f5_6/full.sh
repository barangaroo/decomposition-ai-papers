#!/bin/sh
# full.sh -- commands for the FULL f5_6 runs (R_{F5}(D) >= 13 for all 6-dim division algebras over F_5).
# NOT meant to be run casually: the decisive exhaustions take many CPU-hours. Timings in the comments
# come from the original runs' logs (copies in logs/f5_6/); the auditor's machine was shared, with load
# average 20-28, so its CPU times are inflated. Run from the package root: sh verify/f5_6/full.sh
# (or copy individual commands). Thread count: env JOBS (default 8).
#
# First run quick.sh once: it builds every binary used below into verify/f5_6/build/.
cd "$(dirname "$0")" || exit 1
JOBS=${JOBS:-8}
HERE=$(pwd)
DATA=$(cd ../../data/f5_6 && pwd) || exit 1
B=$HERE/build
mkdir -p "$B/full" && cd "$B/full" || exit 1
cp "$DATA/G31.txt" "$DATA/classes_31.txt" "$DATA/stratified_100_orbits.txt" .

######## Search: classification, MI pair orbits, S_3-reduced triple counts ########
# enum_12_6_6: 1.6 s wall on 4 threads.  classify_12_6_6: 13.7 s on 4 threads (writes classes_31.txt,
# classes.json, summary_classify.txt into the given folder).  mi_ref: 31.5 s on 4 threads.
"$B/enum_12_6_6"
"$B/classify_12_6_6" .
c++ -std=c++20 -O3 -o "$B/mi_ref" "$HERE/search/cpp/mi_ref.cpp" -lpthread && "$B/mi_ref" .
# stage2_exhaust_f5 --count-only reproduces the per-row MI-coset / S_3-orbit-task / triple counts of
# data/f5_6/s3_exact_triple_counts.txt (time not recorded in the search's logs).
"$B/stage2_exhaust_f5" --dir . --threads "$JOBS" --count-only --u-start 0 --u-end 30

######## Search: the two full exhaustions (CPU builds of the CUDA verifiers) ########
# Verifier A: 2,460,139 ms wall (41.0 min) on 18 threads, all 31 rows, 532,333,983 triples,
#             42 weight-7 survivors, 0 division algebras (logs/f5_6/search/verify_a_full.log).
# Verifier B: 3,999,225 ms wall (66.7 min) on 18 threads, same counts (verify_b_full.log).
"$B/verify_cuda_a_cpu" --classes classes_31.txt --full --u-start 0 --u-end 30 --threads "$JOBS" --out-json verify_a_full.json
"$B/verify_cuda_b_cpu" --classes classes_31.txt --full --u-start 0 --u-end 30 --threads "$JOBS" --out-json verify_b_full.json
# GPU route: search/cuda/run_colab_gpu.ipynb with nvcc -O3 -std=c++17 (not used for the published logs).

######## Search: pure-Python stdlib cross-check of the 100 stratified orbits ########
# 1,093.5 s wall on 12 worker processes (logs/f5_6/search/verify_100_orbits_and_w7.log).
python3 "$HERE/search/py_verify/verify_100_orbits_and_w7.py" --workers "$JOBS"

######## First-round auditor (audit/) ########
# analyze_classes.py: all 31 class invariants, |Aut(S6)|, |PAut_mon|, mass sums; about 5 CPU-min.
python3 "$HERE/audit/analyze_classes.py" "$DATA/classes.json"
# Normalized-matrix count without the row-1 reduction: stopped after > 25 CPU-min in the original
# audit (superseded by count_rowfixed, which quick.sh runs: about 15 CPU-s for all 10 orbits).
cc -O3 -o "$B/count_normalized" "$HERE/audit/count_normalized.c" && "$B/count_normalized"
# M19 cell (u=v=w=30): MI cosets with mi_cell (plain DFS over S_12), compatible pairs with cell_pairs
# (83.5 s user per part, 2 parts; writes cell19_pairs_part{0,1}.bin (~17 MB each) and
# cell19_sigmas.bin (~9.6 MB) into the current folder), 1/400 subsample solved with the slow solver.
for p in mi_cell cell_pairs cell_solve triples; do cc -O3 -o "$B/$p" "$HERE/audit/$p.c" -lpthread; done
"$B/mi_cell" G31.txt 1 19 19                       # expect MI_perms = 201026 (|L| for M19 vs M19)
"$B/cell_pairs" G31.txt 19 0 2 & "$B/cell_pairs" G31.txt 19 1 2 & wait   # 2,128,727 + 2,126,789 pairs
"$B/cell_solve" G31.txt 19 cell19_pairs_part0.bin 400 7; "$B/cell_solve" G31.txt 19 cell19_pairs_part1.bin 400 7   # 10,639 triples, ~40 ms each
"$B/triples" G31.txt 11 200                        # random MI triples, no symmetry reduction (seed 11)

######## Second-round auditor (audit/full/): the independent FULL exhaustion ########
# Programs open G31.txt in the current folder and ../cell19_*.bin (made by cell_pairs above) one level up,
# so run them from a subfolder of the folder holding the .bin files.
mkdir -p r2/logs && cp G31.txt r2/ && cd r2 || exit 1
for p in cellrun_generic validate cmp_fast; do cc -O3 -o "$B/$p" "$HERE/audit/full/$p.c" -lpthread; done
# validate.c: 600 random instances fast==slow, 12,150,000 Cauchy-Binet checks, 60 M19-cell triples.
"$B/validate"
"$B/cmp_fast" 4000                                 # 533 M19-cell triples, fsfast.h vs fs.h
# M19 cell with the generic solver: 8 jobs x ~567 CPU-s (about 76 CPU-min), 4,255,516 triples, 0 solutions.
for j in 0 1 2 3 4 5 6 7; do "$B/cellrun_generic" $j 8 > logs/cell19_generic_job$j.log & done; wait
# All 31 rows with the auditor's own reduction + fsfast.h (mode 1 = count + solve):
# total 35,717 CPU-s (9.9 CPU-h) user, 5,095 s wall on 8 threads; per row 320 CPU-s (u=30) to
# 5,804 CPU-s (u=7). Result: 532,333,983 triples, 0 solutions, 0 leaves (logs/f5_6/audit/full/row*.log).
cp "$B/rowrun" . && JOBS=$JOBS sh "$HERE/audit/full/run_all.sh"
python3 "$HERE/audit/full/summarize.py" "$DATA/s3_exact_triple_counts.txt"
