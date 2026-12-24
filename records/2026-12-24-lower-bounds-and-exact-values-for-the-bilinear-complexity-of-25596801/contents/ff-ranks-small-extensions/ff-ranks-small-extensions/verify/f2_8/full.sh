#!/bin/sh
# f2_8 FULL runs: every computation behind R_F2(D) >= 22 (8-dim division algebras over F_2, AES field).
# NOT run by quick.sh. Run one section at a time from the package root:
#
#     sh verify/f2_8/full.sh <section>        sections: build search_cpp search_py search_extra audit_pairs
#                                             step4_phase1 step4_search step4_phase2 step4_iso step4_cubes
#                                             step4_lemma_search step4_controls layout check_drat
#
# Env: JOBS (default 2), PYTHON (default python3, with PySAT >= 1.9 / CaDiCaL 1.9.5), CXX, DRAT_TRIM,
#      WORK (output directory for regenerated CNFs/proofs/logs, default ./f2_8_work; needs ~80 GB free for
#      uncompressed proofs during the step-4 runs, ~16 GB after gzip).
# Times in the comments are the ORIGINAL runs (wall-clock on a shared Apple-silicon machine unless noted);
# logs of those runs are in logs/f2_8/.  Software: CaDiCaL 1.9.5 via PySAT (python-sat 1.9.dev24),
# drat-trim git 2e3b2dc (2024-11-25), clang++ -std=c++20 -O3.
set -e
ROOT=$(pwd)
F=$ROOT/verify/f2_8
DATA=$ROOT/data/f2_8
B=$F/build
JOBS=${JOBS:-2}
PY=${PYTHON:-python3}
CXX=${CXX:-c++}
DT=${DRAT_TRIM:-drat-trim}
WORK=${WORK:-$ROOT/f2_8_work}
mkdir -p "$WORK"
export PYTHONDONTWRITEBYTECODE=1
cxx() { echo "$CXX -std=c++20 -O3 -pthread $*"; $CXX -std=c++20 -O3 -pthread "$@"; }

case "${1:-}" in
build)
  mkdir -p "$B"
  cxx "$F/search/track_b_lb22/verify_lb22_theorem.cpp" -o "$B/verify_lb22_theorem"
  cxx "$F/search/verify/drat_verify.cpp" -o "$B/drat_verify"
  cxx "$F/audit/mi_audit.cpp" -o "$B/mi_audit"
  cxx "$F/audit/step4/mi_search.cpp" -o "$B/mi_search"      # also used as mi_search_cubes / mi_search_branch
  cxx "$F/audit/step4/mi_lemma.cpp" -o "$B/mi_lemma"        # also used as mi_lemma_cubes (env CUBEDEPTH)
  cxx "$F/audit/step4/iso.cpp" -o "$B/iso"
  # search cross-check programs; those that WRITE data files get a private copy of data/f2_8
  mkdir -p "$WORK/search_data"; cp "$DATA"/all_21_8_8_codes.txt "$DATA"/aut_groups.txt "$WORK/search_data/"
  for p in check_dual_d5 classify_13_7_4 verify_13_7_4_nosym classify_21_8_8 dump_auts gen_c20_branches \
           crosscheck_pi20_rank analyze_code4_exact_v2; do
    cxx -DF28_DATA="\"$WORK/search_data\"" "$F/search/track_b_lb22/$p.cpp" -o "$B/$p"
  done ;;

search_cpp)
  # Search master verifier, all 5 parts.  Original: 211 s on 15 threads; audit re-run 590 s on 3 threads
  # (Part 1 0.4 s, Part 2 2 s, Part 3 70 s, Part 4 516 s, Part 5 1.6 s).  Log: logs/f2_8/audit/their_cpp_run.log
  "$B/verify_lb22_theorem" "$JOBS" | tee "$WORK/search_cpp_full.log" ;;

search_py)
  # Search pure-Python stdlib verifier (independent algorithms/symmetry breaks), all 78 pairs + Part 5.
  # Original: Parts 1-3 516 s with 15 workers (logs/f2_8/search/lb22_parts123_report.json); Parts 4-5 625 s with
  # 15 workers, 14 heavy pairs deferred (lb22_parts45_fast.json), finished by run_final7_py.py /
  # run_final8_double_sym_py.py (272 s; lb22_part4_final8_report.json, lb22_part4_all78_summary.json).
  cd "$WORK"
  "$PY" "$F/search/verify/independent_verify_lb22.py" --parts 1,2,3 --workers "$JOBS" --out-json lb22_parts123_report.json
  "$PY" "$F/search/verify/independent_verify_lb22.py" --parts 4,5 --workers "$JOBS" --out-json lb22_parts45.json
  "$PY" "$F/search/verify/run_final8_double_sym_py.py" ;;

search_extra)
  # Search cross-checks (each a few seconds to minutes): [18,10,5] nonexistence, the 47 [13,7,>=4] residual codes
  # (with and without symmetry breaking), the 13 [21,8,8] codes, Aut groups, Lemma 3 with reversed MRV, AG(2,3)
  # orbit structure 16x432 + 3x216 + 1x108 + 2x54 = 7,776.  Writers use the private copy in $WORK/search_data.
  for p in check_dual_d5 classify_13_7_4 verify_13_7_4_nosym classify_21_8_8 dump_auts crosscheck_pi20_rank analyze_code4_exact_v2; do
    echo "== $p"; "$B/$p"
  done
  cmp "$WORK/search_data/all_21_8_8_codes.txt" "$DATA/all_21_8_8_codes.txt" && echo "classification output identical to data/f2_8" ;;

audit_pairs)
  # Auditor's first, naive solver (mi_audit, 40 s limit per pair); original: 20/91 decided, 71 timeouts
  # (logs/f2_8/audit/pairs_45s.log).  Plus own AG(2,3) enumeration (28 s; own_enum_AG23_symB.log) and controls.
  JOBS=$JOBS sh "$F/audit/run_pairs.sh"
  AUTF=$DATA/aut_groups.txt "$B/mi_audit" enum "$DATA/all_21_8_8_codes.txt" 4 ;;

step4_phase1)
  # Phase 1: direct SAT+DRAT for all 91 oriented pairs (78 of the 12 B1=0 classes + 13 with the zero-coordinate
  # code #11), CaDiCaL with 3,000 s limit, drat-trim -t 20000.  Original: 78 UNSAT (total solve 6,458 s),
  # (4,4) SAT, 12 TIMEOUT; drat-trim on the 78 proofs 5,735 s in total (logs: sat_all.log, drat_recheck.log).
  # CNF + proof land in $WORK/cnf/pair_A_B.{cnf,drat}.gz and are byte-identical to the manifest.
  cd "$WORK"
  cat "$DATA/step4/pairlist.txt" | DRAT_TRIM=$DT PY=$PY xargs -P "$JOBS" -n 2 sh "$F/audit/step4/one_pair.sh" | tee sat_all.log ;;

step4_search)
  # Method (a): auditor's exact search on all 91 pairs.  Original: 300 s limit (search_all.log), then 3,600 s /
  # 2,400 s for the remaining pairs (search_hard.log, search_hard2.log); 65 pairs decided, 14,614 CPU-s in total.
  # The 5 pairs certified ONLY by this search: (12,6) 186 s, (8,9) 1,092 s, (9,9) 1,499 s, (12,12) 2,188 s,
  # (12,8) 398 s.
  JOBS=$JOBS sh "$F/audit/step4/run_search.sh" 3600 | tee "$WORK/search_all.log"
  for p in "12 6" "8 9" "9 9" "12 12" "12 8"; do "$B/mi_search" pair $p "$DATA/all_21_8_8_codes.txt" "$DATA/aut_groups.txt"; done ;;

step4_phase2)
  # Phase 2/3: branch on p = pi(s), s = special coordinate of B, reduce each branch to 20 coordinates (A punctured
  # at p vs E = B_even punctured at s) and certify with CaDiCaL + DRAT.  Outputs $WORK/branches/lemma_*.{cnf,drat}.gz.
  # Original solve times (s): (6,6) p0 118.8, p11 0.1, p13 swap 909.9; (8,6) p0 swap 305.8, p11 swap 1,951;
  # (8,8) p0 swap 1,528, p11 swap 1,737; (10,10) p0 0.1, p10 0.1; (12,10) p0 0.1, p12 0.1, p13 swap 2,456;
  # (10,6) p0 0.1, p10 0.1; (10,8) p0 0.7, p10 368  (logs: lemma_all.log, lemma_all2.log, lemma_swap*.log).
  # The special branches p = 20 are the C20/E instances (section step4_cubes).
  cd "$WORK"
  for j in "6 6 0 20" "6 6 11 20" "10 10 0 20" "10 10 10 20" "12 10 0 20" "12 10 12 20" "10 6 0 20" "10 6 10 20" "10 8 0 20" "10 8 10 20"; do
    echo "$j"; done | F28_WORK=$WORK DRAT_TRIM=$DT xargs -P "$JOBS" -L 1 "$PY" "$F/audit/step4/branch_pair.py" lemma
  for j in "6 6 13 20" "8 6 0 20" "8 6 11 20" "8 8 0 20" "8 8 11 20" "12 10 13 20"; do
    echo "$j --swap"; done | F28_WORK=$WORK DRAT_TRIM=$DT xargs -P "$JOBS" -L 1 "$PY" "$F/audit/step4/branch_pair.py" lemma ;;

step4_iso)
  # |Aut(C20)| = 23,040 and explicit isomorphisms A'_8 -> A'_6, A'_10 -> A'_6 (about 110 s each).
  "$B/iso" "$DATA/step4/iso_in_6.txt" "$WORK/aut_C20_from6.txt"
  "$B/iso" "$DATA/step4/iso_in_8_to_6.txt" "$WORK/iso_8_to_6.txt"
  "$B/iso" "$DATA/step4/iso_in_10_to_6.txt" "$WORK/iso_10_to_6.txt"
  for f in aut_C20_from6 iso_8_to_6 iso_10_to_6; do cmp "$WORK/$f.txt" "$DATA/step4/$f.txt" && echo "$f identical"; done ;;

step4_cubes)
  # C20/E6, C20/E8, C20/E10 lemma instances (special branches): exact search to depth 5 with Aut(C20) (23,040)
  # gives 95, 95, 87 cubes; each cube CNF (no symmetry clauses + unit clauses) solved by CaDiCaL, proof checked
  # by drat-trim.  Original: E6 cubes 3-94 s each, E8 10-243 s each (13,733 s of solve time logged for E6+E8,
  # run with 3-4 workers in several parts), E10 1,165 s wall with all 87 cubes (logs: hcube_lemma_*.log).
  cd "$WORK"
  for e in "6_6 E6" "6_8 E8" "6_10 E10"; do set -- $e
    F28_WORK=$WORK F28_BIN=$B DRAT_TRIM=$DT "$PY" "$F/audit/step4/cube_lemma_sat.py" \
      "$DATA/step4/lemma_inst_$1.txt" "$DATA/step4/aut_C20_from6.txt" 5 "$JOBS" "lemma_C20_$2" | tee "hcube_lemma_$2.log"
  done ;;

step4_lemma_search)
  # Exact search on the three C20/E instances (independent of the DRAT cubes).  Original: 188 s, 210 s, 358 s,
  # 15,140,989 / 14,032,677 / 20,771,696 nodes (lemma_search.log).
  for i in 6_6 6_8 6_10; do "$B/mi_lemma" "$DATA/step4/lemma_inst_$i.txt" "$DATA/step4/aut_C20_from6.txt"; done ;;

step4_controls)
  # Positive controls: SAT model count 7,776 for AG(2,3) (7.6 s); two-sided branch scheme on AG(2,3): 7,776 copies
  # (69 s wall); SAT/search on F16/F32/AES-24 decomposition codes; 20-coordinate reduction on AG(2,3) is SAT.
  cd "$WORK"
  "$PY" "$F/audit/step4/sat_pair.py" 4 4 --count
  F28_WORK=$WORK DRAT_TRIM=$DT "$PY" "$F/audit/step4/branch_pair.py" branches 4 4 0 "$JOBS" --count
  F28_WORK=$WORK DRAT_TRIM=$DT "$PY" "$F/audit/step4/branch_pair.py" lemma 4 4 0 0
  for c in ctrl_f16 ctrl_f32 ctrl_aes24; do for p in "0 1" "0 2" "1 2"; do
    "$PY" "$F/audit/step4/sat_pair.py" $p --codes "$DATA/$c.txt"; "$B/mi_search" pair $p "$DATA/$c.txt"; done; done ;;

layout)
  # Arrange the regenerated certificates in the layout of data/f2_8/drat_manifest.sha256 under $WORK/drat_layout.
  L=$WORK/drat_layout; mkdir -p "$L/phase1" "$L/branches"
  grep -E '  phase1/.*\.(cnf|drat)$' "$DATA/drat_manifest.sha256" | sed -E 's/^[0-9a-f]+  phase1\///' | while read -r f; do
    ln -sf "$WORK/cnf/$f.gz" "$L/phase1/$f.gz"; done
  grep -E '  branches/.*\.(cnf|drat)$' "$DATA/drat_manifest.sha256" | sed -E 's/^[0-9a-f]+  branches\///' | while read -r f; do
    ln -sf "$WORK/branches/$f.gz" "$L/branches/$f.gz"; done
  for e in E6 E8 E10; do
    mkdir -p "$L/cubes/C20_$e"; H=$WORK/hcubes/lemma_C20_$e
    ln -sf "$H/base.cnf.gz" "$L/cubes/C20_$e/base.cnf.gz"
    cp "$H/cubes_d5_part0.txt" "$L/cubes/C20_$e/cubes_d5.txt"
    cmp "$L/cubes/C20_$e/cubes_d5.txt" "$DATA/step4/cubes_C20_${e}_d5.txt"
    for d in "$H"/c*.drat.gz; do ln -sf "$d" "$L/cubes/C20_$e/$(basename "$d")"; done
  done
  echo "layout in $L" ;;

check_drat)
  # Check EVERY proof (371 = 78 phase-1 + 16 branches + 277 cubes) and compare SHA-256 with the manifest.
  # Argument: a directory in the manifest layout (default: $WORK/drat_layout from `layout`).
  JOBS=$JOBS DRAT_TRIM=$DT sh "$F/check_drat_dir.sh" "${2:-$WORK/drat_layout}" ;;

*)
  sed -n '2,16p' "$0"; exit 1 ;;
esac
