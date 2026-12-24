#!/bin/sh
# quick.sh -- small re-checks for f5_6:
#   R_{F5}(D) >= 13 for every 6-dimensional division algebra D over F_5, hence R_{F5}(F_{5^6}) = 13
#   (and the symmetric rank of F_{5^6} over F_5 is 13).
#
# Usage (from the package root):   JOBS=2 sh verify/f5_6/quick.sh
# Builds everything into verify/f5_6/build/ and runs small checks only (no full exhaustion; see
# full.sh). About 14 CPU-minutes in total; with JOBS=2 roughly 8-9 minutes of wall time.
# Every check prints "PASS f5_6: ..." or "FAIL f5_6: ..."; the exit status is nonzero if any fails.
#
#   search/  = the search's own verifiers (C++ classifier, CPU builds of the two CUDA verifiers A/B,
#             stage-2 exhauster, pure-Python stdlib verifiers)
#   audit/  = first-round independent auditor;  audit/full/ = second-round auditor (full exhaustion)
# Note: classify_12_6_6 always uses 4 threads (hard-wired in the search's source, ~45 CPU-s).

cd "$(dirname "$0")" || exit 1
JOBS=${JOBS:-2}
CC=${CC:-cc}
CXX=${CXX:-c++}
HERE=$(pwd)
DATA=$(cd ../../data/f5_6 && pwd) || { echo "FAIL f5_6: data directory ../../data/f5_6 not found"; exit 1; }
B=$HERE/build
W=$B/work
rm -rf "$W"
mkdir -p "$B" "$W"
NFAIL=0
T0=$(date +%s)

pass() { echo "PASS f5_6: $1"; }
fail() { echo "FAIL f5_6: $1"; NFAIL=$((NFAIL + 1)); }
# expect "<what>" <file> "<fixed string>" ["<fixed string>" ...] : all strings must occur in file
expect() {
  what=$1; f=$2; shift 2; ok=1
  for pat in "$@"; do
    if ! grep -F -q -- "$pat" "$f" 2>/dev/null; then ok=0; echo "   missing in $(basename "$f"): $pat"; fi
  done
  if [ $ok = 1 ]; then pass "$what"; else fail "$what"; fi
}
run() { echo "+ $*"; "$@"; }

echo "== f5_6 quick check: JOBS=$JOBS"
echo "== building into verify/f5_6/build/"
BUILD_OK=1
for p in enum_12_6_6 classify_12_6_6 stage2_exhaust_f5; do
  run $CXX -std=c++20 -O3 -o "build/$p" "search/cpp/$p.cpp" -lpthread || BUILD_OK=0
done
for p in verify_cuda_a verify_cuda_b; do
  run $CXX -std=c++20 -O3 -DHOST_ONLY -x c++ -o "build/${p}_cpu" "search/cuda/$p.cu" -lpthread || BUILD_OK=0
done
for p in count_rowfixed solve_file; do
  run $CC -O3 -o "build/$p" "audit/$p.c" || BUILD_OK=0
done
for p in rowrun ctrl2 cmp_fast2 leafcheck; do
  run $CC -O3 -o "build/$p" "audit/full/$p.c" -lpthread || BUILD_OK=0
done
if [ $BUILD_OK = 1 ]; then pass "build of all verifiers"; else fail "build of all verifiers"; fi

cd "$W" || exit 1
cp "$DATA/G31.txt" .
mkdir -p logs

########## 1. Classification of [12,6,>=6]_5 codes and mass formula ##########
echo "== 1. classification (search C++, search Python, auditor C)"
"$B/enum_12_6_6" > enum.out 2>&1
expect "search enumerator: 10 row-1 orbits, 361556 nodes, 239752 systematic solutions, |N| = 882213120" enum.out \
  "Total nodes     : 361556" "Total solutions : 239752" "Total |N|       : 882213120"
mkdir -p cls
"$B/classify_12_6_6" cls > classify.out 2>&1
expect "search classifier: 31 monomial classes, mass sum |N| = 882213120, 8842988696371200 distinct codes" classify.out \
  "TOTAL: 31 classes, |N| = 882213120, distinct codes = 8842988696371200" "have |S_6 cap S_6^c| >= 6 (NONE is self-intersecting.)"
if cmp -s cls/classes_31.txt "$DATA/classes_31.txt" && cmp -s cls/classes.json "$DATA/classes.json"; then
  pass "classifier output reproduces the shipped class list (classes_31.txt, classes.json) byte for byte"
else fail "classifier output reproduces the shipped class list"; fi

python3 "$HERE/search/py_verify/verify_classification_and_sym.py" > pycls.out 2>&1
expect "Python (search): 31 classes audited, 465 pairs inequivalent, mass 882,213,120; |S6 cap S6^c| >= 6 => symmetric rank >= 13" pycls.out \
  "ALL 31/31 classes PASSED exact independent audit." "[PASS] 5. All 465 pairs strictly non-equivalent" \
  "sum |N(M_i)|      = 882,213,120 (exact match to 882,213,120)" "|S_6 cap S_6^c| range: [6, 110]"
JOBS=$JOBS python3 "$HERE/search/py_verify/verify_enum_independent.py" > pyenum.out 2>&1
expect "Python (search) systematic enumeration: 361,556 nodes, 239,752 solutions, |N| = 882,213,120" pyenum.out \
  "[PASS] DIGIT-FOR-DIGIT EXACT MATCH ON NODES (361,556), SOLUTIONS (239,752), AND |N| (882,213,120)."
python3 "$HERE/search/py_verify/ast_audit_py_verify.py" > pyast.out 2>&1
expect "Python verifiers are stdlib-only and float-free (AST audit)" pyast.out "ALL 4 VERIFICATION SCRIPTS PASSED"

# auditor: normalized-matrix count with row 1 fixed to each of the 10 orbit representatives
grep -v '^#' "$DATA/row1_orbits.txt" | awk '{print $1}' > reps.txt
xargs -P "$JOBS" -I{} sh -c "\"$B/count_rowfixed\" {} > rowfixed_{}.out 2>&1" < reps.txt
NORM=$(grep -v '^#' "$DATA/row1_orbits.txt" | while read -r rep size rest; do
  s=$(sed -n 's/.*solutions(rows2..5 increasing)=\([0-9]*\).*/\1/p' "rowfixed_$rep.out"); echo "$size ${s:-0}"; done |
  awk '{t += $1 * $2 * 24; n += $1} END {print t, n}')
if [ "$NORM" = "882213120 1620" ]; then
  pass "auditor count_rowfixed: sum over 10 row-1 orbits (1620 rows) of size*solutions*4! = 882213120"
else fail "auditor count_rowfixed mass (got '$NORM', expected '882213120 1620')"; fi

########## 2. Positive and negative controls ##########
echo "== 2. positive / negative controls"
python3 "$HERE/search/py_verify/verify_w7_and_posctrl.py" > pyw7.out 2>&1
if grep -q FAIL pyw7.out; then fail "Python (search) controls report a FAIL"; else
expect "Python (search) positive controls: weight-7 Cauchy-Binet identity, F_{5^4} rank 8, F_{5^5} rank 10, planted 31/31" pyw7.out \
  "[PASS] 1b. EXACT Weight-7 Cauchy-Binet identity" "[PASS] Positive Control (k=4, n=8 Elliptic [8,4,4]_5 AG code" \
  "[PASS] Positive Control (k=5, n=10 Elliptic [10,5,5]_5 AG code" "[PASS] 4a. Planted recovery verified on ALL 31/31 classes"; fi

"$B/solve_file" "$DATA/controls/poscontrol_instances.txt" > pos1.out 2>&1
expect "auditor slow solver, positive controls F_{5^n} n=2..6 (R=6,6,9,12,15): 640/160/96/80/44 scalings found" pos1.out \
  "instance 0 n=2 R=6 codewords=6 solutions=640" "instance 1 n=3 R=6 codewords=31 solutions=160" \
  "instance 2 n=4 R=9 codewords=156 solutions=96" "instance 3 n=5 R=12 codewords=781 solutions=80" \
  "instance 4 n=6 R=15 codewords=3906 solutions=44"
"$B/solve_file" "$DATA/controls/negcontrol_instances.txt" > neg1.out 2>&1
if [ "$(grep -c 'solutions=0 ' neg1.out)" = 9 ] && [ "$(grep -c '^instance' neg1.out)" = 9 ]; then
  pass "auditor slow solver, 9 negative controls (one column of C3 perturbed): 0 solutions each"
else fail "auditor slow solver, negative controls"; fi

python3 "$HERE/audit/full/make_poscontrol2.py" 1 > /dev/null 2>&1
if cmp -s pos2_seed1.txt "$DATA/controls/pos2_seed1.txt" && cmp -s pos2_seed1_planted.txt "$DATA/controls/pos2_seed1_planted.txt" \
   && cmp -s neg2_seed1.txt "$DATA/controls/neg2_seed1.txt"; then
  pass "auditor control generator (seed 1) reproduces the shipped control instances"
else fail "auditor control generator (seed 1) reproduces the shipped control instances"; fi
"$B/ctrl2" "$DATA/controls/pos2_seed1.txt" "$DATA/controls/pos2_seed1_planted.txt" > pos2.out 2>&1 &
"$B/ctrl2" "$DATA/controls/neg2_seed1.txt" > neg2.out 2>&1 &
wait
sed -n '/^== seed 1 positive/,/^== seed 1 negative/p' "$HERE/../../logs/f5_6/audit/full/controls_fast.log" | grep '^instance' > pos2.ref
sed -n '/^== seed 1 negative/,/^== seed 2 positive/p' "$HERE/../../logs/f5_6/audit/full/controls_fast.log" | grep '^instance' > neg2.ref
if [ "$(grep -c 'planted_found=YES' pos2.out)" = 24 ] && cmp -s pos2.out pos2.ref; then
  pass "auditor fast solver, positive controls (seed 1): planted scaling found in 24/24 runs, counts = original log"
else fail "auditor fast solver, positive controls (seed 1)"; fi
if [ "$(grep -c 'solutions=0 ' neg2.out)" = 28 ] && cmp -s neg2.out neg2.ref; then
  pass "auditor fast solver, negative controls (seed 1): 0 solutions in 28/28 runs, output = original log"
else fail "auditor fast solver, negative controls (seed 1)"; fi

"$B/cmp_fast2" > cmpfast2.out 2>&1
expect "auditor: table-driven vs generic front end on 1500 random class triples, 0 mismatches" cmpfast2.out \
  "random class triples=1500 weight-7 constraint-multiset mismatches=0; searched with weight-6 deadness ignored=1500: node mismatches=0 solution mismatches=0"
"$B/leafcheck" > leafcheck.out 2>&1
expect "auditor: leaf (exact 3906-word determinant) path, 1000 random tests, 0 mismatches" leafcheck.out \
  "leaf-path tests=1000 mismatches=0"

########## 3. Search verifiers A, B and stage 2 on the 100 stratified orbits ##########
echo "== 3. search verifiers on the 100 stratified orbits (all 31 classes)"
"$B/verify_cuda_a_cpu" --classes "$DATA/classes_31.txt" --verify-100 "$DATA/stratified_100_orbits.txt" --threads "$JOBS" > va.out 2>&1
expect "search Verifier A: self-tests (planted 31/31, F_{5^4} rank-8 control) and 100 orbits / 28003 triples, 0 division algebras" va.out \
  "[VERIFIER A OK] All self-tests PASSED" \
  "orbits=100 triples=28003 zero_kills=0 w7_surv=0 div_algs=0 checksum=0x62d194baa3a70000"
"$B/verify_cuda_b_cpu" --classes "$DATA/classes_31.txt" --verify-100 "$DATA/stratified_100_orbits.txt" --threads "$JOBS" > vb.out 2>&1
expect "search Verifier B: self-tests and 100 orbits / 28003 triples, 0 division algebras, same checksum" vb.out \
  "[VERIFIER B OK] All independent self-tests PASSED" \
  "orbits=100 triples=28003 zero_kills=0 w7_surv=0 div_algs=0 checksum=0x62d194baa3a70000"
mkdir -p s2 && cp "$DATA/classes_31.txt" "$DATA/stratified_100_orbits.txt" s2/
"$B/stage2_exhaust_f5" --dir s2 --threads "$JOBS" --bench-100 > s2.out 2>&1
if grep -F -q "Total triples solved : 28003" s2.out && grep -F -q "DIVISION ALGEBRAS    : 0" s2.out \
   && cmp -s s2/bench_100_checksums.txt "$DATA/bench_100_checksums.txt"; then
  pass "search stage-2 exhauster: 100 orbits, 28003 triples, 0 division algebras, per-orbit checksums = shipped file"
else fail "search stage-2 exhauster on the 100 orbits"; fi

########## 4. Auditor's independent reduction + exhaustion on sample rows ##########
echo "== 4. second-round auditor: own S_3/PAut reduction, full row u=30 (M19 cell) solved, row u=27 counted"
"$B/rowrun" G31.txt 30 "$JOBS" 1 > row30.out 2>&1
expect "auditor rowrun u=30 (M19, trivial PAut): 201026 MI cosets, 4255516 triples, ALL solved, 0 division algebras" row30.out \
  "MI cosets per class: M19:201026  total=201026" \
  "triples(no inversion reduction)=4255516  triples(search-style reduction)=4255516" \
  "u=30 SOLVED 4255516 triples (search-style set), solutions=0, dead=0,"
if [ -f logs/row30_solutions.txt ] && [ ! -s logs/row30_solutions.txt ] && cmp -s logs/row30_cells.txt "$HERE/../../logs/f5_6/audit/full/row30_cells.txt"; then
  pass "auditor rowrun u=30: empty solutions file, per-cell counts = original full run"
else fail "auditor rowrun u=30 solutions/cells files"; fi
# class-side mass from the auditor's own |S6| and |PAut_mon| (printed by rowrun): sum 6!*6!*4*|S6|/|PAut|
MASS=$(sed -n 's/^classes (rank:id |S6| |Aut(S6)| |PAut_mon|)://p' row30.out | tr ' ' '\n' | grep / |
  awk -F/ '{n++; t += 2073600 * $2 / $4; if ($3 != $4) bad++} END {printf "%d %d %d", n, t, bad + 0}')
if [ "$MASS" = "31 882213120 0" ]; then
  pass "auditor class data: |Aut(S6)| = |PAut_mon| for 31/31 classes and sum 2073600*|S6|/|PAut| = 882213120 = normalized count (classification complete)"
else fail "auditor class-side mass (got '$MASS')"; fi
"$B/rowrun" G31.txt 27 "$JOBS" 0 > row27.out 2>&1
expect "auditor rowrun u=27 (M10, |PAut|=4; all four cases u<v<w, u<v=w, u=v<w, u=v=w): 458798 MI cosets, 5344402 triples" row27.out \
  "u=27 a=M10: MI cosets per class: M10:64272 M20:60506 M18:116864 M19:217156  total=458798" \
  "triples(no inversion reduction)=6067685  triples(search-style reduction)=5344402"
if cmp -s logs/row27_cells.txt "$HERE/../../logs/f5_6/audit/full/row27_cells.txt"; then
  pass "auditor rowrun u=27: per-cell triple counts = original full run"
else fail "auditor rowrun u=27 per-cell counts"; fi
SW=$(awk '!/^#/ && ($1 == 27 || $1 == 30) {printf "%s:%s:%s ", $1, $4, $6}' "$DATA/s3_exact_triple_counts.txt")
if [ "$SW" = "27:458798:5344402 30:201026:4255516 " ]; then
  pass "search's own counts for rows 27 and 30 (mi_ge_u, s3_triples) equal the auditor's recount"
else fail "search vs auditor row counts (got '$SW')"; fi

T1=$(date +%s)
echo "== f5_6 quick check finished in $((T1 - T0)) s wall, $NFAIL failure(s); outputs in verify/f5_6/build/work/"
[ $NFAIL = 0 ]
