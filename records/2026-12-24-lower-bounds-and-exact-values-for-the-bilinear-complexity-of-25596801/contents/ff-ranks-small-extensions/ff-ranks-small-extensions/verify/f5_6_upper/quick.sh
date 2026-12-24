#!/bin/sh
# Upper bound for part f5_6: an explicit symmetric bilinear algorithm of length 13 for F_{5^6} over F_5.
# Run from the package root:  sh verify/f5_6_upper/quick.sh   (a few seconds)
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}
FAILS=0
pass() { echo "PASS f5_6_upper: $1"; }
fail() { echo "FAIL f5_6_upper: $1"; FAILS=$((FAILS+1)); }
rm -rf build; mkdir -p build
$PY check_rank13.py ../../data/f5_6_upper/rank13_f5_6.json > build/check.log 2>&1 \
  && pass "shipped algorithm: 13 symmetric terms reproduce all 36 basis products of F_{5^6}" || fail "check of shipped algorithm"
$PY build_rank13.py build/rebuilt.json > build/build.log 2>&1 && cmp -s build/rebuilt.json ../../data/f5_6_upper/rank13_f5_6.json \
  && pass "rebuilt from the elliptic-curve construction, byte-identical" || fail "rebuild differs"
$PY -c "
import json; J=json.load(open('../../data/f5_6_upper/rank13_f5_6.json')); J['c'][0][0]=(J['c'][0][0]+1)%5
json.dump(J,open('build/tampered.json','w'))"
if $PY check_rank13.py build/tampered.json > build/tamper.log 2>&1; then fail "tampered algorithm was accepted"; else pass "tampered algorithm rejected"; fi
[ $FAILS = 0 ] || exit 1
exit 0
