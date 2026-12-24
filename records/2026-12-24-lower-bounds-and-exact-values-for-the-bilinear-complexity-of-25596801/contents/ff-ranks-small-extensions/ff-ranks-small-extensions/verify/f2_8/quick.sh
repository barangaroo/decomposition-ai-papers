#!/bin/sh
# f2_8 QUICK verification: R_F2(D) >= 22 for every 8-dimensional division algebra D over F_2
# (so the AES field F_{2^8} has bilinear rank in [22,24]).
#
# Usage (from the package root):   sh verify/f2_8/quick.sh
# Env:  JOBS      parallel jobs (default 2)
#       PYTHON    python interpreter (default python3; needs PySAT >= 1.9 for the SAT checks)
#       CXX       C++20 compiler (default c++), CXXFLAGS (default "-std=c++20 -O3 -pthread")
#       DRAT_TRIM path of drat-trim (default: `drat-trim` on PATH; if absent the drat-trim checks are SKIPPED)
# Budget: about 12 CPU-minutes; about 3.5 min wall with JOBS=8, about 6 min with JOBS=2.
#
# What it checks (each line prints PASS/FAIL/SKIP f2_8: ...; exit status is nonzero on any FAIL):
#  * search C++ verifier in smoke-test mode (LB22_QUICK): [18,10,5] nonexistence, from-scratch classification
#    47 [13,7,>=4] residuals -> 13 [21,8,>=8] codes with the published weight/dual/Aut data, C20 codim-1
#    orbit partition 15+20+60+160, AG(2,3) self-pair 7,776 leaves, 22 orbits, 0 MI triples (Part 5);
#  * search pure-Python verifier, Parts 1-2 (independent classification, 47 -> 13, Aut orders, MacWilliams);
#  * auditor: weight distributions + B1..B4 of the 13 codes, equivalence invariants (inv13.py), every listed
#    automorphism re-verified, own enumeration of the AG(2,3) self-pair (7,776 copies, 30,236,976 pairs,
#    0 MI triples), positive controls F16 rank 9 (224 copies, 5,896 MI pairs), F32 rank 13, AES rank 24;
#  * auditor step 4: SAT model count 7,776 for AG(2,3) (CaDiCaL 1.9.5 via PySAT), SAT/search controls,
#    exact search mi_search on sample pairs with the original node counts, including the non-DRAT pair
#    (12,6) (7,799,999 nodes, ~3 CPU-min), exact search of the C20/E6 lemma instance (15,140,989 nodes),
#    |Aut(C20)| = 23,040 by iso.cpp, explicit isomorphisms A'_8 -> A'_6 and A'_10 -> A'_6;
#  * DRAT: regenerate two CNFs + proofs and compare SHA-256 with data/f2_8/drat_manifest.sha256, check the
#    3 sample proofs in data/f2_8/drat_sample with the search's drat_verify.cpp and with drat-trim.
cd "$(dirname "$0")" || exit 1
HERE=$(pwd)
ROOT=$(cd ../.. && pwd)
DATA=$ROOT/data/f2_8
BUILD=$HERE/build
WORK=$BUILD/work
JOBS=${JOBS:-2}
PY=${PYTHON:-python3}
CXX=${CXX:-c++}
CXXFLAGS=${CXXFLAGS:-"-std=c++20 -O3 -pthread"}
CODES=$DATA/all_21_8_8_codes.txt
AUTS=$DATA/aut_groups.txt
export LC_ALL=C
export PYTHONDONTWRITEBYTECODE=1

sha256() { # print the SHA-256 of file $1
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
  elif command -v shasum >/dev/null 2>&1; then shasum -a 256 "$1" | cut -d' ' -f1
  else openssl dgst -sha256 -r "$1" | cut -d' ' -f1; fi
}
manifest_sha() { grep "  $1\$" "$DATA/drat_manifest.sha256" | cut -d' ' -f1; }
find_drat_trim() {
  if [ -n "$DRAT_TRIM" ] && [ -x "$DRAT_TRIM" ]; then echo "$DRAT_TRIM"
  elif command -v drat-trim >/dev/null 2>&1; then command -v drat-trim; fi
}

# ---------------------------------------------------------------------------------------------- jobs
run_job() {
  j=$1; L=$WORK/$j.log
  case $j in
  search_12_6)   # one of the 5 pairs certified only by the exact search (original: 185.5 s)
    "$BUILD/mi_search" pair 12 6 "$CODES" "$AUTS" > "$L" 2>&1 ;;
  lemma_E6)      # C20/E6 lemma instance, special branch of (6,6) and (8,6) (original: 188.5 s)
    "$BUILD/mi_lemma" "$DATA/step4/lemma_inst_6_6.txt" "$DATA/step4/aut_C20_from6.txt" > "$L" 2>&1 ;;
  iso_C20)       # |Aut(C20)| from scratch (about 110 s)
    "$BUILD/iso" "$DATA/step4/iso_in_6.txt" > "$L" 2>&1 ;;
  search_py)
    "$PY" "$HERE/search/verify/independent_verify_lb22.py" --parts 1,2 --workers 1 --out-json "$WORK/search_py.json" > "$L" 2>&1 ;;
  search_cpp)
    LB22_QUICK=1 "$BUILD/verify_lb22_theorem" 1 > "$L" 2>&1 ;;
  audit_enum_AG)
    AUTF=$AUTS "$BUILD/mi_audit" enum "$CODES" 4 > "$L" 2>&1 ;;
  audit_misc)
    {
      "$BUILD/mi_audit" params "$CODES"
      "$BUILD/mi_audit" enum "$DATA/ctrl_f16.txt" 0 1
      for p in "0 1" "0 2" "1 2"; do
        "$BUILD/mi_audit" pair "$DATA/ctrl_f32.txt" $p | sed 's/^/F32 /'
        "$BUILD/mi_audit" pair "$DATA/ctrl_aes24.txt" $p | sed 's/^/AES24 /'
      done
      echo "INV13_BEGIN"; "$PY" "$HERE/audit/inv13.py" "$CODES"; echo "INV13_END"
      "$PY" - "$DATA" <<'PYEOF'
import sys
D = sys.argv[1]
t = open(D + '/all_21_8_8_codes.txt').read().split(); m = int(t[0]); v = list(map(int, t[1:]))
codes = [v[8 * i:8 * i + 8] for i in range(m)]
def span(rows):
    S = {0}
    for r in rows: S |= {x ^ r for x in S}
    return S
def app(x, p):
    y = 0
    for j in range(len(p)):
        if x >> j & 1: y |= 1 << p[j]
    return y
# every listed automorphism is an automorphism; group orders as in autsizes.txt
t = list(map(int, open(D + '/aut_groups.txt').read().split())); i = 0; M = {}
while i < len(t):
    idx, sz = t[i], t[i + 1]; i += 2; M[idx] = [t[i + s * 21:i + (s + 1) * 21] for s in range(sz)]; i += sz * 21
sizes = dict(tuple(map(int, l.split())) for l in open(D + '/autsizes.txt') if l.strip())
bad = 0
for c in range(m):
    S = span(codes[c]); G = M.get(c, [])
    if len(G) != sizes[c] or len(set(map(tuple, G))) != len(G): bad += 1
    for p in G:
        if sorted(p) != list(range(21)) or any(app(r, p) not in S for r in codes[c]): bad += 1
print('AUTCHECK bad=%d orders=%s' % (bad, [len(M.get(c, [])) for c in range(m)]))
# Aut(C20) list (23,040 perms) and explicit isomorphisms A'_8 -> A'_6, A'_10 -> A'_6
def read_iso_in(f):
    t = list(map(int, open(f).read().split())); n, k = t[0], t[1]; return t[2:2 + k], t[2 + k:2 + 2 * k]
X, Y = read_iso_in(D + '/step4/iso_in_6.txt'); SY = span(Y)
A = [tuple(map(int, l.split())) for l in open(D + '/step4/aut_C20_from6.txt') if l.strip()]
okA = len(set(A)) == len(A) and all(sorted(p) == list(range(20)) and all(app(r, p) in SY for r in X) for p in A)
print('AUTC20 count=%d all_valid=%s' % (len(A), okA))
for a in ('8', '10'):
    X, Y = read_iso_in(D + '/step4/iso_in_%s_to_6.txt' % a); SY = span(Y)
    s = tuple(map(int, open(D + '/step4/iso_%s_to_6.txt' % a).readline().split()))
    print('ISO %s->6 sigma_valid=%s' % (a, sorted(s) == list(range(20)) and span([app(r, s) for r in X]) == SY))
PYEOF
    } > "$L" 2>&1 ;;
  sat_count_AG)
    mkdir -p "$WORK/sat" && cd "$WORK/sat" && "$PY" "$HERE/audit/step4/sat_pair.py" 4 4 --count > "$L" 2>&1 ;;
  sat_controls)
    for f in ctrl_f16 ctrl_f32 ctrl_aes24; do for p in "0 1" "0 2" "1 2"; do
      "$PY" "$HERE/audit/step4/sat_pair.py" $p --codes "$DATA/$f.txt" | sed "s/^/$f /"
    done; done > "$L" 2>&1 ;;
  search_misc)
    {
      "$BUILD/mi_search" count 4 4 "$CODES" "$AUTS"
      for f in ctrl_f16 ctrl_f32 ctrl_aes24; do for p in "0 1" "0 2" "1 2"; do
        "$BUILD/mi_search" pair $p "$DATA/$f.txt" | tr '\n' ' ' | sed "s/^/$f /"; echo
      done; done
      for p in "2 3" "2 4" "2 5" "7 9" "12 4" "2 9" "2 2" "12 5" "0 11" "4 11"; do
        "$BUILD/mi_search" pair $p "$CODES" "$AUTS"
      done
    } > "$L" 2>&1 ;;
  regen)   # regenerate CNF + DRAT proof of phase-1 pair (7,4) and branch lemma (12,10) p=12
    R=$WORK/regen; mkdir -p "$R/cnf" && cd "$R" || exit 1
    {
      "$PY" "$HERE/audit/step4/sat_pair_v1_used_for_91_pairs.py" 7 4 --out cnf
      F28_WORK=$R DRAT_TRIM=${DT:-drat-trim-not-installed} "$PY" "$HERE/audit/step4/branch_pair.py" lemma 12 10 12 20
      gunzip -f branches/lemma_12_10_p12_s20.cnf.gz branches/lemma_12_10_p12_s20.drat.gz
      for f in cnf/pair_7_4.cnf cnf/pair_7_4.drat branches/lemma_12_10_p12_s20.cnf branches/lemma_12_10_p12_s20.drat; do
        g=$(echo $f | sed 's#^cnf/#phase1/#')
        echo "SHA $g $(sha256 $f) $(manifest_sha $g)"
      done
    } > "$L" 2>&1 ;;
  drat_sample)
    S=$WORK/drat; mkdir -p "$S" && cd "$S" || exit 1
    {
      for b in pair_7_4 lemma_12_10_p12_s20; do
        gunzip -c "$DATA/drat_sample/$b.cnf.gz" > $b.cnf; gunzip -c "$DATA/drat_sample/$b.drat.gz" > $b.drat
      done
      sh "$HERE/make_cube_cnf.sh" "$DATA/drat_sample/C20_E10_base.cnf.gz" "$DATA/step4/cubes_C20_E10_d5.txt" 0 > C20_E10_c0.cnf
      gunzip -c "$DATA/drat_sample/C20_E10_c0.drat.gz" > C20_E10_c0.drat
      for x in "pair_7_4 phase1/pair_7_4" "lemma_12_10_p12_s20 branches/lemma_12_10_p12_s20" "C20_E10_c0 cubes/C20_E10/c0"; do
        set -- $x
        echo "SHA $2.cnf $(sha256 $1.cnf) $(manifest_sha $2.cnf)"
        echo "SHA $2.drat $(sha256 $1.drat) $(manifest_sha $2.drat)"
        echo "DRATVERIFY $1 $("$BUILD/drat_verify" $1.cnf $1.drat 2>&1 | tail -1)"
        if [ -n "$DT" ]; then
          echo "DRATTRIM $1 $("$DT" $1.cnf $1.drat -t 2000 2>&1 | tr '\r' '\n' | grep -E '^s ' | tr '\n' ' ')"
        fi
      done
    } > "$L" 2>&1 ;;
  *) echo "unknown job $j" > "$L"; return 1 ;;
  esac
  echo $? > "$WORK/$j.rc"
}

if [ "$1" = "--job" ]; then
  DT=$(find_drat_trim); export DT
  run_job "$2"; exit 0
fi

# ---------------------------------------------------------------------------------------------- main
T0=$(date +%s)
FAILS=0
pass() { echo "PASS f2_8: $*"; }
fail() { echo "FAIL f2_8: $*"; FAILS=$((FAILS + 1)); }
skip() { echo "SKIP f2_8: $*"; }
check() { # check "<what>" <command...>: PASS if the command succeeds
  what=$1; shift
  if "$@" >/dev/null 2>&1; then pass "$what"; else fail "$what"; fi
}
has() { grep -F -q -- "$2" "$WORK/$1.log"; }   # has <job> <fixed string>

rm -rf "$BUILD"; mkdir -p "$WORK"
echo "== f2_8 quick: building C/C++ into verify/f2_8/build ($CXX $CXXFLAGS)"
for t in "verify_lb22_theorem search/track_b_lb22/verify_lb22_theorem.cpp" "drat_verify search/verify/drat_verify.cpp" \
         "mi_audit audit/mi_audit.cpp" "mi_search audit/step4/mi_search.cpp" "mi_lemma audit/step4/mi_lemma.cpp" "iso audit/step4/iso.cpp"; do
  set -- $t
  echo "$CXX $CXXFLAGS $2 -o build/$1"
  if $CXX $CXXFLAGS "$2" -o "build/$1" 2> "$WORK/build_$1.err"; then :; else cat "$WORK/build_$1.err"; fail "build $1"; fi
done
[ $FAILS -eq 0 ] && pass "build (6 C++ programs)"

DT=$(find_drat_trim)
HAVE_PYSAT=yes
"$PY" -c "import pysat.solvers; pysat.solvers.Solver(name='cadical195').delete()" >/dev/null 2>&1 || HAVE_PYSAT=no
JOBLIST="search_12_6 lemma_E6 iso_C20 search_py audit_enum_AG search_cpp audit_misc search_misc drat_sample"
[ $HAVE_PYSAT = yes ] && JOBLIST="search_12_6 lemma_E6 iso_C20 search_py audit_enum_AG sat_count_AG regen sat_controls search_cpp audit_misc search_misc drat_sample"
echo "== f2_8 quick: running $(echo $JOBLIST | wc -w | tr -d ' ') jobs with JOBS=$JOBS (logs in verify/f2_8/build/work)"
for j in $JOBLIST; do echo $j; done | xargs -P "$JOBS" -I{} sh "$HERE/quick.sh" --job {}
for j in $JOBLIST; do [ "$(cat "$WORK/$j.rc" 2>/dev/null)" = 0 ] || fail "job $j exited abnormally (see build/work/$j.log)"; done

# --- search C++ verifier, smoke-test mode
check "search C++: [17,9,5] exists, [18,10,5] does not (11,630,486 nodes) => no [20,12,5]" has search_cpp "Target           [18, 10, 5]_2 exists: NO (nodes=11630486)"
check "search C++: 47 inequivalent [13,7,>=4] residual codes" has search_cpp "[13, 7, >= 4]_2: 47 inequivalent codes"
check "search C++: 13 inequivalent [21,8,>=8] codes (1 with B1=1, 8 even, 4 odd)" has search_cpp "[21, 8, >= 8]_2: 13 inequivalent codes"
grep '^    #' "$WORK/search_cpp.log" > "$WORK/classes.txt"
cat > "$WORK/classes.expected" <<'EOF'
    #0 (B1=1 C20+0): W8=130 B1..4=[1,0,0,5]
    #1 (even B1=0 ): W8=98 B1..4=[0,1,1,4] |Aut|=768 (100% verified)
    #2 (even B1=0 ): W8=106 B1..4=[0,1,1,12] |Aut|=1152 (100% verified)
    #3 (even B1=0 ): W8=97 B1..4=[0,1,0,9] |Aut|=144 (100% verified)
    #4 (odd  C20+1): W8=78 B1..4=[0,1,0,6] |Aut|=2304 (100% verified)
    #5 (even B1=0 ): W8=90 B1..4=[0,0,2,10] |Aut|=96 (100% verified)
    #6 (odd  C20+1): W8=66 B1..4=[0,0,2,5] |Aut|=1536 (100% verified)
    #7 (even B1=0 ): W8=102 B1..4=[0,0,4,12] |Aut|=432 (100% verified)
    #8 (even B1=0 ): W8=90 B1..4=[0,0,2,10] |Aut|=24 (100% verified)
    #9 (even B1=0 ): W8=89 B1..4=[0,0,1,15] |Aut|=24 (100% verified)
    #10 (odd  C20+1): W8=64 B1..4=[0,0,1,9] |Aut|=144 (100% verified)
    #11 (even B1=0 ): W8=82 B1..4=[0,0,0,12] |Aut|=128 (100% verified)
    #12 (odd  C20+1): W8=62 B1..4=[0,0,0,13] |Aut|=384 (100% verified)
EOF
check "search C++: per-class W8, B1..B4 and |Aut| as published (13 classes)" cmp -s "$WORK/classes.txt" "$WORK/classes.expected"
check "search C++: C20 codim-1 subcodes in 4 orbits 15+20+60+160" has search_cpp "15 + 20 + 60 + 160 = 255. PASS."
check "search C++: 15 pairs excluded by cov2/cov3, AG(2,3) self-pair SAT with 7,776 leaves" sh -c "grep -q 'cov2/3 UNSAT=15' '$WORK/search_cpp.log' && grep -q 'SAT \[POSITIVE CONTROL & UNIQUE SURVIVOR.\] leaves=7776' '$WORK/search_cpp.log'"
check "search C++ Part 5: 7,776 MI copies of AG(2,3) in 22 Aut-orbits, 0 MI triples" sh -c "grep -q 'Distinct mutually intersecting copies C_2: 7776 (across 22 Aut-orbits)' '$WORK/search_cpp.log' && grep -q 'surviving triples = 0' '$WORK/search_cpp.log' && grep -q 'LB22_QUICK SMOKE TEST COMPLETE' '$WORK/search_cpp.log'"

# --- search pure-Python verifier, Parts 1-2
check "search Python (independent code): [18,10,5] absent, 47 -> 13 classes, Aut orders, MacWilliams, 4,845 4-sets" \
  "$PY" -c "
import json, sys
d = json.load(open('$WORK/search_py.json')); p1 = d['part1']; p2 = d['part2']
assert d['ALL_REQUESTED_PARTS_PASSED'] and p1['control_17_9_5']['exists'] and not p1['target_18_10_5']['exists']
assert p2['codes_13_7_4_count'] == 47 and p2['codes_21_8_8_count'] == 13
assert p2['aut_orders_sorted'] == [24, 24, 96, 128, 144, 144, 384, 432, 768, 1152, 1536, 2304]
assert p2['all_12_auts_100pct_verified'] and p2['macwilliams_algebraic_all_22_weights_verified']
assert p2['c20_universal_4set_covering'] == 4845"

# --- auditor (no shared code with the search)
cat > "$WORK/params.expected" <<'EOF'
code 0 rank 8 dist: 8:97 10:33 12:90 14:30 16:4 18:1 | B1..B4 0 1 0 9
code 1 rank 8 dist: 8:90 10:40 12:96 14:24 16:5 | B1..B4 0 0 2 10
code 2 rank 8 dist: 8:106 12:136 16:13 | B1..B4 0 1 1 12
code 3 rank 8 dist: 8:89 10:41 12:98 14:22 16:4 18:1 | B1..B4 0 0 1 15
code 4 rank 8 dist: 8:102 12:144 16:9 | B1..B4 0 0 4 12
code 5 rank 8 dist: 8:90 10:40 12:96 14:24 16:5 | B1..B4 0 0 2 10
code 6 rank 8 dist: 8:64 9:66 12:60 13:60 16:3 17:2 | B1..B4 0 0 1 9
code 7 rank 8 dist: 8:98 10:32 12:88 14:32 16:5 | B1..B4 0 1 1 4
code 8 rank 8 dist: 8:62 9:68 12:64 13:56 16:1 17:4 | B1..B4 0 0 0 13
code 9 rank 8 dist: 8:82 10:64 12:72 14:32 16:5 | B1..B4 0 0 0 12
code 10 rank 8 dist: 8:66 9:64 12:56 13:64 16:5 | B1..B4 0 0 2 5
code 11 rank 8 dist: 8:130 12:120 16:5 | B1..B4 1 0 0 5
code 12 rank 8 dist: 8:78 9:52 12:48 13:72 16:1 17:4 | B1..B4 0 1 0 6
EOF
grep '^code ' "$WORK/audit_misc.log" > "$WORK/params.txt"
check "auditor: the 13 shipped codes have rank 8, d = 8, weight and dual distributions as in the theorem table" cmp -s "$WORK/params.txt" "$WORK/params.expected"
sed -n '/^INV13_BEGIN/,/^INV13_END/p' "$WORK/audit_misc.log" | grep -v INV13 > "$WORK/inv13.txt"
check "auditor: equivalence invariants (cov2, cov3, W8-degree profile) as logged, 13 pairwise distinct" sh -c "cmp -s '$WORK/inv13.txt' '$ROOT/logs/f2_8/audit/inv13.log' && [ \$(cut -d' ' -f2- '$WORK/inv13.txt' | sort -u | wc -l) -eq 13 ]"
check "auditor: every listed automorphism re-verified; |Aut| = 144,96,1152,24,432,24,144,768,384,128,1536,0,2304" has audit_misc "AUTCHECK bad=0 orders=[144, 96, 1152, 24, 432, 24, 144, 768, 384, 128, 1536, 0, 2304]"
check "auditor: |Aut(C20)| = 23,040 recomputed by iso.cpp" has iso_C20 "ISO count=23040"
check "auditor: stored Aut(C20) list has 23,040 distinct valid automorphisms" has audit_misc "AUTC20 count=23040 all_valid=True"
check "auditor: explicit isomorphisms A'_8 -> A'_6 and A'_10 -> A'_6 (C20/E8, C20/E10 reductions)" sh -c "grep -q 'ISO 8->6 sigma_valid=True' '$WORK/audit_misc.log' && grep -q 'ISO 10->6 sigma_valid=True' '$WORK/audit_misc.log'"
check "auditor positive control: AG(2,3) self-pair has 7,776 distinct MI copies" sh -c "grep -q 'distinct copies 7776' '$WORK/audit_enum_AG.log' && grep -q 'copies not MI with A: 0' '$WORK/audit_enum_AG.log'"
check "auditor Step 5: all 30,236,976 pairs of AG(2,3) copies tested, 0 MI triples" has audit_enum_AG "triple pairs tested 30236976, MI (C2,C3) pairs found 0"
check "auditor control F16 rank 9 ([9,4,4]): 224 MI copies, 5,896 MI (C2,C3) pairs found" sh -c "grep -q 'distinct copies 224 ' '$WORK/audit_misc.log' && grep -q 'MI (C2,C3) pairs found 5896' '$WORK/audit_misc.log'"
check "auditor controls F32 rank 13 and AES rank 24: all 6 pairs SAT" sh -c "[ \$(grep -E '^(F32|AES24) pair .* result SAT' '$WORK/audit_misc.log' | wc -l) -eq 6 ]"

# --- auditor step 4: SAT encoding and exact search
if [ $HAVE_PYSAT = yes ]; then
  check "step 4 SAT encoding: AG(2,3) self-pair has exactly 7,776 models (= MI bijections / 432)" has sat_count_AG "SATCOUNT A=4 B=4 |Aut(A)|=432 solver=cadical195 models=7776"
  check "step 4 SAT encoding: 9 positive controls (F16, F32, AES-24) SAT with MI-rechecked witness" sh -c "[ \$(grep -c 'result=SAT .*model_recheck_MI=True' '$WORK/sat_controls.log') -eq 9 ]"
else
  skip "SAT encoding checks (PySAT with CaDiCaL 1.9.5 not importable by $PY)"
fi
check "step 4 exact search: AG(2,3) self-pair 7,776 canonical leaves" has search_misc "SEARCH count A=4 B=4 |Aut(A)|=432 result=SAT nodes=160648 leaves=7776"
check "step 4 exact search: 9 positive controls SAT, witnesses MI-rechecked" sh -c "[ \$(grep -c 'witness recheck MI=1 SEARCH pair .* result=SAT' '$WORK/search_misc.log') -eq 9 ]"
for x in "2 3 21481" "2 4 20875" "2 5 22597" "7 9 34792" "12 4 21788" "2 9 17598" "2 2 69875" "12 5 90183" "0 11 1" "4 11 1"; do
  set -- $x
  check "step 4 exact search: pair ($1,$2) UNSAT with $3 nodes (as logged)" grep -q "SEARCH pair A=$1 B=$2 .*result=UNSAT nodes=$3 " "$WORK/search_misc.log"
done
check "step 4 exact search: non-DRAT pair (12,6) UNSAT, 7,799,999 nodes (as logged)" has search_12_6 "SEARCH pair A=12 B=6 |Aut(A)|=2304 result=UNSAT nodes=7799999 "
check "step 4 exact search: C20/E6 lemma instance UNSAT, 15,140,989 nodes (as logged)" has lemma_E6 "|Aut(A)|=23040 result=UNSAT nodes=15140989 "

# --- DRAT
if [ $HAVE_PYSAT = yes ]; then
  for f in phase1/pair_7_4.cnf phase1/pair_7_4.drat branches/lemma_12_10_p12_s20.cnf branches/lemma_12_10_p12_s20.drat; do
    check "DRAT regeneration: $f byte-identical to the manifest (SHA-256)" sh -c "grep '^SHA $f ' '$WORK/regen.log' | awk '{exit !(\$3 == \$4 && length(\$3) == 64)}'"
  done
fi
for f in phase1/pair_7_4 branches/lemma_12_10_p12_s20 cubes/C20_E10/c0; do
  check "DRAT sample $f: CNF and proof match the manifest (SHA-256)" sh -c "[ \$(grep -E '^SHA $f\\.(cnf|drat) ' '$WORK/drat_sample.log' | awk '\$3 == \$4 && length(\$3) == 64' | wc -l) -eq 2 ]"
done
for b in pair_7_4 lemma_12_10_p12_s20 C20_E10_c0; do
  check "DRAT sample $b: proof valid by the search's drat_verify.cpp (RUP/RAT checker)" sh -c "grep '^DRATVERIFY $b ' '$WORK/drat_sample.log' | grep -q '\"valid\": true.*\"derived_empty_clause\": true'"
done
if [ -n "$DT" ]; then
  for b in pair_7_4 lemma_12_10_p12_s20 C20_E10_c0; do
    check "DRAT sample $b: drat-trim s VERIFIED" sh -c "grep '^DRATTRIM $b ' '$WORK/drat_sample.log' | grep -q 's VERIFIED'"
  done
else
  echo "SKIP f2_8: drat-trim not found"
fi

T1=$(date +%s)
echo "== f2_8 quick: $FAILS failure(s), wall $((T1 - T0)) s, JOBS=$JOBS"
[ $FAILS -eq 0 ]
