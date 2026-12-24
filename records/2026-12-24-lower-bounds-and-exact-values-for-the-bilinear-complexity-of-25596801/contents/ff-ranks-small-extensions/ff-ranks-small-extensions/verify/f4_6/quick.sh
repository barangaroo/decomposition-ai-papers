#!/bin/sh
# Checks for part f4_6: R_{F4}(D) >= 13 for every 6-dimensional division algebra D over F4.
# Run from the package root:  sh verify/f4_6/quick.sh
# Two programs that share no code: search/verify_gf4_12_6_6_theorem.cpp (C++, ~30 s) and
# audit/verify_row14_f4_6.py (Python stdlib, ~17 min on 2 cores). Both assert and exit non-zero on failure.
# Set F4_6_SKIP_PY=1 to skip the slow Python run.
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}
B=build
FAILS=0
pass() { echo "PASS f4_6: $1"; }
fail() { echo "FAIL f4_6: $1"; FAILS=$((FAILS+1)); }
rm -rf $B; mkdir -p $B
c++ -std=c++20 -O3 -pthread search/verify_gf4_12_6_6_theorem.cpp -o $B/f46 || fail "build"
( ./$B/f46 > $B/cpp.log 2>&1 ) && grep -q "357,128,352 configs, 0 survivors" $B/cpp.log \
  && pass "C++: uniqueness of the [12,6,6]_4 code, control, 2016 triples x 177147 scalings, 0 survivors" \
  || fail "C++ verifier (see $B/cpp.log)"
if [ "${F4_6_SKIP_PY:-0}" = 1 ]; then echo "SKIP f4_6: Python verifier (F4_6_SKIP_PY=1)"; else
( $PY audit/verify_row14_f4_6.py > $B/py.log 2>&1 ) && grep -q "survivors (D scalings not killed): 0" $B/py.log \
  && pass "Python: 3664 PSL(2,11)-reduced triples, all scalings excluded" \
  || fail "Python verifier (see $B/py.log)"
fi
[ $FAILS = 0 ] || exit 1
exit 0
