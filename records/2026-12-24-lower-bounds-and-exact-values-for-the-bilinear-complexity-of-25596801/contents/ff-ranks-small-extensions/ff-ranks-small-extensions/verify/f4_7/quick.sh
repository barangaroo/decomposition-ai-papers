#!/bin/sh
# quick.sh -- small re-checks for Theorem f4_7:
#   R_{F4}(D) >= 16 for every 7-dimensional division algebra D over F_4  (so R(F_{4^7}/F_4) in [16,17]).
#
# Usage (from the package root):   JOBS=2 sh verify/f4_7/quick.sh
#   JOBS   number of checks run in parallel (default 2); every check itself is single-threaded,
#          so JOBS is also the number of cores used.
#   CC, CXX, PYTHON   compilers / interpreter (default cc, c++, python3).
#
# What is checked (expected numbers are hard-coded below and compared against program output):
#   search verifiers (verify/f4_7/search, C++20 and pure-stdlib Python):
#     - Griesmer / (10,3)-arc bounds, cyclic codes, 5691 candidate rows      (phase0_bounds_and_bch)
#     - classification of [15,7,>=7]_4 into 4 classes, mass formula 18,040,320 (classify_full_15_7_7,
#       check_15_7_7_structure, py step1)
#     - SAMPLE of the 2-mode MI search over S_15: C++ pairs (3,3),(3,1),(1,1),(1,0),(0,0); Python pairs
#       (3,3),(3,1),(1,1); C++ no-bad6 cross-check (3,3),(1,1)                (full run: full.sh)
#     - 3-mode reduction (84 + 600 triples -> 32 reps) and the decisive trilinear sieve, all 32 triples x
#       3^14 scalings, 0 survivors, with positive controls F_{4^3} (60 survivors) and F_{4^4} (6 survivors)
#     - C++ <-> Python artefact cross-check and AST audit
#   independent auditor code (verify/f4_7/audit):
#     - round 1: from-scratch normalized-matrix enumeration (18,040,320), class invariants / PAut groups /
#       mass formula, expansion of MI sets, 3-mode reduction for M_0, the sieve on all 32 representative
#       triples, sieve positive control (rank-5 algorithm for F_{4^3}: 20/81 survivors, truth kept)
#     - step 4: S7/NI tables, automorphism groups (14,60,8,120), exact MI search on ordered pairs (1,1)
#       and (3,3) with definitional re-verification (7,920 / 0), positive control on S_8 (rank-8
#       algorithm for F_{4^4}: 6,596 MI permutations by 4 methods, identity among them)
#     - optional (needs PySAT, solver CaDiCaL 1.5.3 via python-sat): SAT enumeration of the S_8 control.
#       If PySAT is missing this check prints SKIP and does not fail.
# Budget: measured 554 CPU-s (9.2 CPU-min), 292 s wall with JOBS=2; with JOBS=8 the longest single
# check (auditor classes_check.py, ~176 s) bounds the wall time (estimate ~3.5 min incl. build).
# Each check prints "PASS f4_7: <what>" or "FAIL f4_7: <what>"; the exit status is nonzero on any FAIL.
# Logs of every check are left in verify/f4_7/build/logs/ (delete build/ when done).

cd "$(dirname "$0")" || exit 2
ROOT=$(pwd)
D="$ROOT/../../data/f4_7"
BLD="$ROOT/build"
BIN="$BLD/bin"
LOG="$BLD/logs"
PY=${PYTHON:-python3}
CC=${CC:-cc}
CXX=${CXX:-c++}
export ROOT D BLD BIN LOG PY

# ---------------------------------------------------------------------------------------------------
# helpers
pass() { echo "PASS f4_7: $*" >> "$RES"; }
fail() { echo "FAIL f4_7: $*" >> "$RES"; }
# expect LOGFILE 'fixed string' ...  -> 0 iff every string occurs in LOGFILE
expect() {
  _f=$1; shift; _ok=0
  for _s in "$@"; do
    if ! grep -F -q -- "$_s" "$_f"; then echo "  missing in $(basename "$_f"): $_s" >> "$RES.why"; _ok=1; fi
  done
  return $_ok
}
verdict() { # verdict STATUS what...
  _st=$1; shift
  if [ "$_st" -eq 0 ]; then pass "$*"; else fail "$*"; fi
}

# ---------------------------------------------------------------------------------------------------
# individual checks (run as: sh quick.sh __task NAME); each is single-threaded
run_task() {
  T=$1; L="$LOG/$T.log"; RES="$LOG/$T.res"; : > "$RES"; : > "$L"
  export JOBS=1
  export F47_DATA="$D/search" F47_OUT="$BLD/search"
  case $T in
  sw_phase0)
    "$BIN/phase0_bounds_and_bch" > "$L" 2>&1; s=$?
    expect "$L" "Exhaustive max (k, 3)-arc in PG(2,4) = 9" \
      "Total cyclic [15, 7]_4 codes checked: 75, with d >= 7: 18" \
      "Verified K_T|_U is [9, 2, 7]_4." "at dist >= 5 from K_T|_U: 5691 / 16384" || s=1
    verdict $s "search phase0: no (10,3)-arc in PG(2,4) (so no [10,3,7]_4, [14,7,7]_4), 18/75 cyclic [15,7,7]_4, 5691 candidate rows"
    ;;
  sw_classify)
    "$BIN/classify_full_15_7_7" > "$L" 2>&1; s=$?
    expect "$L" "(B) Pure Monomial, NO orb_id, MAX_Z:   nodes=27222, raw_sols=6704, total normalized |N|=18040320" \
      "(C) Pure Monomial, NO orb_id, NO MAX_Z:nodes=27222, raw_sols=6704, total normalized |N|=18040320" \
      "Total monomial equivalence classes: 4" \
      "Normalized |N(M_0)|: observed=4976640, Orbit-Stabilizer predicted=4976640" \
      "Normalized |N(M_1)|: observed=1451520, Orbit-Stabilizer predicted=1451520" \
      "Normalized |N(M_2)|: observed=10886400, Orbit-Stabilizer predicted=10886400" \
      "Normalized |N(M_3)|: observed=725760, Orbit-Stabilizer predicted=725760" \
      "TOTAL |N| observed=18040320, Orbit-Stabilizer sum=18040320" || s=1
    verdict $s "search classification: exactly 4 classes of [15,7,>=7]_4, mass formula 4976640+1451520+10886400+725760 = 18040320"
    "$BIN/check_15_7_7_structure" > "$LOG/sw_structure.log" 2>&1; s=$?
    cmp -s "$BLD/search/classes_15_7_7.txt" "$D/search/classes_15_7_7.txt" || s=1
    verdict $s "search check_15_7_7_structure regenerates data/f4_7/search/classes_15_7_7.txt byte-identically"
    ;;
  sw_enum_sample)
    F47_PAIRS="3,3 3,1 1,1 1,0 0,0" "$BIN/enum_mi_pairs_15_7_7" > "$L" 2>&1; s=$?
    expect "$L" "Pair (M_3, M_3): nodes=39952170, total_MI_in_S15=0, raw_found=0, exact_double_coset_orbits=0" \
      "Pair (M_3, M_1): nodes=34073675, total_MI_in_S15=0, raw_found=0, exact_double_coset_orbits=0" \
      "Pair (M_1, M_0): nodes=48659429, total_MI_in_S15=0, raw_found=0, exact_double_coset_orbits=0" \
      "Pair (M_1, M_1): nodes=62739935, total_MI_in_S15=7920, raw_found=132, exact_double_coset_orbits=2" \
      "Pair (M_0, M_0): nodes=331132740, total_MI_in_S15=252, raw_found=18, exact_double_coset_orbits=3" || s=1
    # the orbit representatives written for (1,1) and (0,0) must equal the shipped ones
    for p in "1 1" "0 0"; do
      sed -n "/^PAIR $p /,/^PAIR/p" "$BLD/search/mi_pair_orbits_15_7_7.txt" | grep -v '^PAIR' > "$LOG/sw_enum_new_$$.txt"
      sed -n "/^PAIR $p /,/^PAIR/p" "$D/search/mi_pair_orbits_15_7_7.txt" | grep -v '^PAIR' > "$LOG/sw_enum_old_$$.txt"
      cmp -s "$LOG/sw_enum_new_$$.txt" "$LOG/sw_enum_old_$$.txt" || { s=1; echo "  orbit reps differ for pair $p" >> "$RES.why"; }
    done
    rm -f "$LOG/sw_enum_new_$$.txt" "$LOG/sw_enum_old_$$.txt"
    verdict $s "search C++ 2-mode MI search SAMPLE (5 of 10 pairs): (M1,M1)=7920 [2 orbits], (M0,M0)=252 [3 orbits], (M3,M3)=(M3,M1)=(M1,M0)=0"
    ;;
  sw_3mode)
    "$BIN/check_3mode_and_trilinear_15_7_7" > "$L" 2>&1; s=$?
    expect "$L" "Expanded full MI set |X| in S_15: 252 (expected from enum: 252)" \
      "Expanded full MI set |X| in S_15: 7920 (expected from enum: 7920)" \
      ">>> TOTAL 3-MODE MI TRIPLES FOR M_0 = 84 <<<" ">>> TOTAL 3-MODE MI TRIPLES FOR M_1 = 600 <<<" || s=1
    [ "$(grep -c 'Independent MI check on all .* perms: failures = 0' "$L")" -eq 2 ] || s=1
    verdict $s "search 3-mode reduction: |X0|=252, |X1|=7920 re-checked; 84 (M0) + 600 (M1) valid support triples"
    ;;
  sw_trilinear)
    "$BIN/verify_trilinear_15_7_7" > "$L" 2>&1; s=$?
    expect "$L" "POSITIVE CONTROL ([6,3,4]_4 F_{4^3}/F_4): 3^5=243 scalings, sieve_killed=183, det_checked=60, SURVIVORS=60" \
      "POSITIVE CONTROL ([8,4,4]_4 F_{4^4}/F_4): 3^7=2187 scalings, sieve_killed=2181, det_checked=6, SURVIVORS=6" || s=1
    verdict $s "search sieve positive controls: F_{4^3} length-6 (60/243 survive) and F_{4^4} rank 8 (6/2187 survive)"
    s=0
    expect "$L" "Total candidate triples checked: 32" "Total (triple, D_3) configurations tested: 153055008" \
      "Remaining checked by exact 7x7 determinant: 0" ">>> GRAND TOTAL SURVIVORS = 0 <<<" || s=1
    [ "$(grep -c 'sieve_killed=4782969/4782969, det_checked=0, SURVIVORS=0' "$L")" -eq 32 ] || s=1
    verdict $s "search trilinear sieve (full): 32 triples x 3^14 = 153,055,008 scalings, 0 survivors"
    ;;
  sw_audit_proof)
    "$BIN/audit_target_d_proof" > "$L" 2>&1; s=$?
    expect "$L" "in Orbit #1? NO" "(M_3, M_3): total_MI_in_S15 = 0 (expected 0)" \
      "(M_1, M_1): total_MI_in_S15 = 7920 (expected 7920)" \
      "32 / 32 triples 100% killed by weight-6 dual codewords alone (max remaining = 0)" || s=1
    verdict $s "search audit: no-bad6 search (M3,M3)=0, (M1,M1)=7920; weight-6 dual collisions alone kill all 32 triples"
    ;;
  py_step1)
    "$PY" search/py/step1_bounds_and_classify.py > "$L" 2>&1; s=$?
    expect "$L" "Classified all 6704 raw normalized matrices into 4 monomial classes" \
      "Monomial class assignment of all 18 cyclic [15,7,7]_4 codes: {1: 12, 3: 6}" "ALL CHECKS PASSED" || s=1
    "$PY" -c "import json,sys; sys.exit(0 if json.load(open(sys.argv[1]))==json.load(open(sys.argv[2])) else 1)" \
      "$BLD/search/classified_15_7_7.json" "$D/search/classified_15_7_7.json" || s=1
    verdict $s "search Python step1: bounds + independent classification (4 classes from 6704 raw matrices); JSON equals shipped"
    ;;
  py_step2)
    F47_PAIRS="3,3 3,1 1,1" F47_NOBAD6=0 "$PY" search/py/step2_verify_mi_pairs.py > "$L" 2>&1; s=$?
    expect "$L" "Verified bad6 dual lemma directly on ALL 4 classes (399/399 weight-6 dual supports)" \
      "[CHECK] pair (3,3): total_MI_in_S15=0 orbits=0" "[CHECK] pair (3,1): total_MI_in_S15=0 orbits=0" \
      "[CHECK] pair (1,1): total_MI_in_S15=7920 orbits=2" "Step 2 SAMPLE run: all checks on the selected pairs PASSED" || s=1
    verdict $s "search Python 2-mode MI search SAMPLE (double-coset dual-MRV): (M3,M3)=0, (M3,M1)=0, (M1,M1)=7920"
    ;;
  py_step3)
    "$PY" search/py/step3_verify_3mode_and_trilinear.py > "$L" 2>&1; s=$?
    expect "$L" "Total (triple, D_3) configurations tested: 153,055,008" \
      "Killed by WEIGHT-6 DUAL SCHUR COLLISIONS ALONE: 153,055,008" ">>> GRAND TOTAL SURVIVORS = 0 <<<" "ALL CHECKS PASSED" || s=1
    verdict $s "search Python 3-mode reduction + weight-6 sieve (full): 32 triples, 0 / 153,055,008 survivors"
    ;;
  py_step4)
    "$PY" search/py/step4_positive_controls.py > "$L" 2>&1; s=$?
    expect "$L" "3^5 = 243 scalings: sieve_killed = 183 (0 false kills), det_checked = 60, SURVIVORS = 60" \
      "3^7 = 2187 scalings: sieve_killed = 2181 (0 false kills), det_checked = 6, SURVIVORS = 6" \
      "Step 4 positive controls ALL PASSED" || s=1
    verdict $s "search Python positive controls: survivors reconstruct F_{4^3} and F_{4^4} (60 and 6 survivors)"
    ;;
  py_cross)
    "$PY" search/py/cross_check_cpp_and_ast.py > "$L" 2>&1; s=$?
    [ "$(grep -c '^\[PASS\]' "$L")" -eq 6 ] || s=1
    verdict $s "search C++ <-> Python artefacts agree (S7/S8/S6d, all 10 MI pair orbit lists) + AST audit (no floats)"
    ;;
  au_enum)
    "$BIN/enum_normalized" > "$L" 2>&1; s=$?
    expect "$L" "single-row candidates (f>=5): 5691" \
      "unordered 5-sets: 150336 ; ordered normalized tuples (x120): 18040320" \
      "A7=336 : sets=41472 ordered=4976640" "A7=405 : sets=108864 ordered=13063680" || s=1
    verdict $s "auditor enumeration of normalized matrices: 150336 sets = 18040320 ordered (A7=336: 4976640, A7=405: 13063680)"
    ;;
  au_classes)
    mkdir -p "$BLD/r1c" && cd "$BLD/r1c" || exit 1
    "$PY" "$ROOT/audit/round1/classes_check.py" "$D/audit/classes.json" > "$L" 2>&1; s=$?
    expect "$L" "|S6d|=84 |Aut(S7,S8,S6d)|=14 |PAut_mon|=7 |PAut_semi|=14 diag_nullity=1 mass=720*576*|S6d|/|PAut_mon|=4976640" \
      "|S6d|=105 |Aut(S7,S8,S6d)|=60 |PAut_mon|=30 |PAut_semi|=60 diag_nullity=1 mass=720*576*|S6d|/|PAut_mon|=1451520" \
      "|S6d|=105 |Aut(S7,S8,S6d)|=8 |PAut_mon|=4 |PAut_semi|=8 diag_nullity=1 mass=720*576*|S6d|/|PAut_mon|=10886400" \
      "|S6d|=105 |Aut(S7,S8,S6d)|=120 |PAut_mon|=60 |PAut_semi|=120 diag_nullity=1 mass=720*576*|S6d|/|PAut_mon|=725760" \
      "TOTAL predicted normalized matrices: 18040320" || s=1
    for i in 0 1 2 3; do cmp -s "paut_semi_M_$i.json" "$D/audit/paut_semi_M_$i.json" || s=1; done
    verdict $s "auditor class invariants: d=7, d_perp=6, |PAut_mon|=7/30/4/60, mass formula sums to 18040320; PAut groups equal shipped"
    ;;
  au_threemode)
    mkdir -p "$BLD/r1t" && cd "$BLD/r1t" || exit 1
    for i in 0 1 2 3; do cp "$D/audit/paut_semi_M_$i.json" .; done
    "$PY" "$ROOT/audit/round1/expand_X.py" "$D/audit/classes.json" "$D/search/mi_pairs_15_7_7.json" > "$L" 2>&1; s=$?
    expect "$L" "M_0: reps=3 expanded |X|=252 non-MI elements=0" "M_1: reps=2 expanded |X|=7920 non-MI elements=0" || s=1
    cmp -s mine_X0.txt "$D/audit/mine_X0.txt" && cmp -s mine_X1.txt "$D/audit/mine_X1.txt" || s=1
    verdict $s "auditor expansion of MI orbit reps: |X0|=252, |X1|=7920, all MI by rank criterion; lists equal shipped"
    F47_CLASSES=0 "$PY" "$ROOT/audit/round1/threemode.py" "$D/audit/classes.json" si >> "$L" 2>&1; s=$?
    expect "$L" "class M_0: |X|=252 valid 3-mode pairs=1176 gauge orbits=3" || s=1
    n=0; for f in si/*.txt; do cmp -s "$f" "$D/audit/sieve_inputs/$(basename "$f")" || s=1; n=$((n+1)); done
    [ "$n" -eq 92 ] || s=1
    verdict $s "auditor 3-mode reduction for M_0: 1176 valid pairs, 3 gauge orbits; 92 sieve inputs equal shipped (M_1 part: full.sh)"
    ;;
  au_sieve)
    s=0; n=0
    for f in "$D"/audit/sieve_inputs/M*_rep*.txt; do
      "$BIN/sieve" "$f" >> "$L" 2>&1 || s=1; n=$((n+1))
    done
    [ "$n" -eq 32 ] || s=1
    [ "$(grep -c 'scalings=4782969 sieve_survivors=0 exact_division_survivors=0' "$L")" -eq 32 ] || s=1
    verdict $s "auditor sieve on all 32 representative triples (12 M_0 + 20 M_1): 0 survivors of 3^14 each"
    ;;
  au_posctl)
    mkdir -p "$BLD/r1p" && cd "$BLD/r1p" || exit 1
    s=0
    for seed in 1 2 3; do
      "$PY" "$ROOT/audit/round1/posctl_gen.py" $seed > f64_$seed.txt 2>> "$L" || s=1
      "$BIN/sieve" f64_$seed.txt >> "$L" 2>&1 || s=1
    done
    [ "$(grep -c 'scalings=81 sieve_survivors=20 exact_division_survivors=20 truth_D3_killed=0' "$L")" -eq 3 ] || s=1
    { echo "5 3 99 98"; sed 1d f64_1.txt; } > f64_nosieve.txt
    "$BIN/sieve" f64_nosieve.txt >> "$L" 2>&1 || s=1
    expect "$L" "scalings=81 sieve_survivors=81 exact_division_survivors=20 truth_D3_killed=0" || s=1
    verdict $s "auditor sieve positive control (rank-5 algorithm for F_{4^3}, 3 disguises): truth kept, 20/81 survive = exact count without sieve"
    ;;
  s4_tables)
    mkdir -p "$BLD/s4t" && cd "$BLD/s4t" || exit 1
    "$PY" "$ROOT/audit/step4/prep.py" "$D/audit/classes.txt" 7 tables15.txt > "$L" 2>&1; s=$?
    cmp -s tables15.txt "$D/audit/tables15.txt" || s=1
    for a in 0 1 2 3; do "$BIN/mi" aut tables15.txt $a aut$a.txt >> "$L" 2>&1 || s=1; cmp -s aut$a.txt "$D/audit/aut$a.txt" || s=1; done
    expect "$L" "code 0: n=15 k=7 d=7 A_d=336 |S_d|=112 |NI|=1148" "code 1: n=15 k=7 d=7 A_d=405 |S_d|=135 |NI|=1215" \
      "aut code 0: |G|=14" "aut code 1: |G|=60" "aut code 2: |G|=8" "aut code 3: |G|=120" || s=1
    verdict $s "auditor step4 tables (|S7|,|NI|) = (112,1148),(135,1215)x3 and (S7,NI)-automorphism groups 14/60/8/120; equal shipped"
    ;;
  s4_mi11)
    mkdir -p "$BLD/s4a" && cd "$BLD/s4a" || exit 1
    "$BIN/mi" mi "$D/audit/tables15.txt" 1 1 1 0 sol_11.txt "$D/audit/aut1.txt" > "$L" 2>&1; s=$?
    expect "$L" "pair (1,1) part 0/1 symbreak=1 |G_a|=60: found=132 nodes=112515515" || s=1
    cmp -s sol_11.txt "$D/audit/raw_sol_11.txt" || s=1
    "$PY" "$ROOT/audit/step4/expand_verify.py" "$D/audit/classes.txt" 7 1 1 "$D/audit/aut1.txt" X_11.txt sol_11.txt >> "$L" 2>&1 || s=1
    expect "$L" "pair (1,1): raw=132 expanded |X|=7920 definitional-non-MI=0 raw*|G_a|=7920" || s=1
    cmp -s X_11.txt "$D/audit/mine_X1.txt" || s=1
    verdict $s "auditor step4 exact MI search (M1,M1): 132 raw x |G|=60 = 7920, all MI by definition, set equal to search-derived list"
    ;;
  s4_mi33)
    mkdir -p "$BLD/s4b" && cd "$BLD/s4b" || exit 1
    "$BIN/mi" mi "$D/audit/tables15.txt" 3 3 1 0 sol_33.txt "$D/audit/aut3.txt" > "$L" 2>&1; s=$?
    expect "$L" "pair (3,3) part 0/1 symbreak=1 |G_a|=120: found=0 nodes=72457123" || s=1
    [ -s sol_33.txt ] && s=1
    verdict $s "auditor step4 exact MI search (M3,M3): 0 MI permutations (72,457,123 nodes)"
    ;;
  s4_posctl)
    mkdir -p "$BLD/s4p" && cd "$BLD/s4p" || exit 1
    s=0
    "$PY" "$ROOT/audit/step4/posctl.py" > "$L" 2>&1 || s=1
    expect "$L" "rank-8 algorithm for F_{4^4} verified on all 65536 pairs" || s=1
    cmp -s posctl_codes.txt "$D/audit/posctl_codes.txt" || s=1
    "$PY" "$ROOT/audit/step4/prep.py" posctl_codes.txt 4 posctl_tables.txt >> "$L" 2>&1 || s=1
    "$BIN/mi" aut posctl_tables.txt 0 aut.txt >> "$L" 2>&1 || s=1
    "$BIN/mi" nosym posctl_tables.txt 0 1 1 0 nosym.txt >> "$L" 2>&1 || s=1
    "$BIN/mi" mi posctl_tables.txt 0 1 1 0 raw_sym.txt aut.txt >> "$L" 2>&1 || s=1
    "$PY" "$ROOT/audit/step4/expand_verify.py" posctl_codes.txt 4 0 1 aut.txt X_sym.txt raw_sym.txt >> "$L" 2>&1 || s=1
    "$PY" "$ROOT/audit/step4/brute.py" posctl_codes.txt 4 0 1 brute.txt >> "$L" 2>&1 || s=1
    expect "$L" "aut code 0: |G|=2" "pair (0,1): raw=3298 expanded |X|=6596 definitional-non-MI=0" \
      "brute force S_8 pair (0,1): MI count=6596 identity_is_MI=True" || s=1
    sort nosym.txt > nosym_sorted.txt
    for f in nosym_sorted.txt X_sym.txt brute.txt; do cmp -s "$f" "$D/audit/posctl_mi_S8.txt" || s=1; done
    verdict $s "auditor step4 positive control on S_8 (rank-8 algorithm for F_{4^4}): 6596 MI perms by no-sym search, sym search+expansion, brute force; identity included"
    ;;
  s4_sat)
    mkdir -p "$BLD/s4p2" && cd "$BLD/s4p2" || exit 1
    if ! "$PY" -c "import pysat.solvers" > /dev/null 2>&1; then
      echo "SKIP f4_7: auditor SAT enumeration of the S_8 positive control (needs PySAT / python-sat)" >> "$RES"; exit 0
    fi
    "$PY" "$ROOT/audit/step4/sat_mi.py" "$D/audit/posctl_codes.txt" 4 0 1 sat.txt > "$L" 2>&1; s=$?
    expect "$L" "MI clauses=121 solutions=6596" || s=1
    cmp -s sat.txt "$D/audit/posctl_mi_S8.txt" || s=1
    verdict $s "auditor SAT (PySAT/CaDiCaL, definitional encoding) on the S_8 positive control: same 6596 MI permutations"
    ;;
  *) echo "FAIL f4_7: unknown task $T" >> "$RES" ;;
  esac
}

if [ "${1:-}" = "__task" ]; then
  run_task "$2"
  exit 0
fi

# ---------------------------------------------------------------------------------------------------
# build
JOBS=${JOBS:-2}
mkdir -p "$BIN" "$LOG" "$BLD/search" || exit 2
rm -f "$LOG"/*.res "$LOG"/*.res.why
t0=$(date +%s)
echo "== f4_7: building into verify/f4_7/build/bin"
bfail=0
for p in phase0_bounds_and_bch classify_full_15_7_7 check_15_7_7_structure enum_mi_pairs_15_7_7 \
         check_3mode_and_trilinear_15_7_7 verify_trilinear_15_7_7 audit_target_d_proof; do
  echo "$CXX -std=c++20 -O3 -Wall -Wextra -Werror -pthread search/cpp/$p.cpp -o build/bin/$p"
  "$CXX" -std=c++20 -O3 -Wall -Wextra -Werror -pthread "search/cpp/$p.cpp" -o "$BIN/$p" || bfail=1
done
for p in round1/enum_normalized round1/sieve step4/mi; do
  b=$(basename $p)
  echo "$CC -O2 audit/$p.c -o build/bin/$b"
  "$CC" -O2 "audit/$p.c" -o "$BIN/$b" || bfail=1
done
if [ $bfail -ne 0 ]; then echo "FAIL f4_7: build"; exit 1; fi

# ---------------------------------------------------------------------------------------------------
# run checks, longest first, JOBS at a time
TASKS="au_classes sw_enum_sample py_step1 au_sieve sw_audit_proof s4_mi11 au_enum py_step2 s4_mi33
       py_step3 sw_trilinear au_threemode s4_tables sw_classify s4_posctl au_posctl s4_sat sw_3mode
       sw_phase0 py_step4 py_cross"
echo "== f4_7: running $(echo $TASKS | wc -w | tr -d ' ') checks with JOBS=$JOBS"
printf '%s\n' $TASKS | xargs -n 1 -P "$JOBS" sh "$ROOT/quick.sh" __task

nfail=0
for t in $TASKS; do
  if [ -s "$LOG/$t.res" ]; then cat "$LOG/$t.res"; else echo "FAIL f4_7: check $t produced no verdict"; nfail=$((nfail+1)); fi
  if [ -s "$LOG/$t.res.why" ]; then cat "$LOG/$t.res.why"; fi
  n=$(grep -c '^FAIL' "$LOG/$t.res" 2>/dev/null); nfail=$((nfail + ${n:-0}))
done
t1=$(date +%s)
echo "== f4_7: $nfail failure(s); wall time $((t1 - t0)) s (JOBS=$JOBS)"
[ $nfail -eq 0 ]
