#!/bin/sh
# Mutation tests: each corrupted input below must make its checker FAIL.
# Run from the archive root: sh verify/mutation.sh
set -u
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fails=0
expect_fail() { # name, command...
    name=$1; shift
    if "$@" > "$work/out" 2>&1; then
        echo "MUTATION NOT DETECTED: $name"; fails=$((fails + 1))
    else
        echo "rejected as expected: $name"
    fi
}
# 1. Witness with two adjacent vertices: replace the last vertex of the 86-set by vertex 1 (adjacent to 0).
mkdir "$work/w1" && cp witness.py "$work/w1/"
python3 -c "
import json; d=json.load(open('witness.json')); d['all'][-1]=1
json.dump(d, open('$work/w1/witness.json','w'))"
expect_fail "86-set with an edge" python3 "$work/w1/witness.py"
# 2. upper.cpp asked to exclude 84 (attained) instead of 85 in a parity class.
sed 's/possible(p, 85) || possible(all ^ p, 85)/possible(p, 84) || possible(all ^ p, 84)/' upper.cpp > "$work/u.cpp"
cmp -s upper.cpp "$work/u.cpp" && { echo "sed did not apply"; exit 1; }
c++ -std=c++17 -O3 "$work/u.cpp" -o "$work/u" && expect_fail "upper.cpp target 84" "$work/u"
# 3. independent.cpp asked to exclude 84 instead of 85.
sed 's/85/84/g' independent.cpp > "$work/i.cpp"
cmp -s independent.cpp "$work/i.cpp" && { echo "sed did not apply"; exit 1; }
cc -O3 -c mis.c -o "$work/mis.o" && c++ -std=c++17 -O3 "$work/i.cpp" "$work/mis.o" -o "$work/i" && expect_fail "independent.cpp target 84" "$work/i"
[ "$fails" = 0 ] && echo "MUTATION TESTS OK: 3 corrupted inputs rejected" || { echo "MUTATION TESTS FAILED: $fails"; exit 1; }
