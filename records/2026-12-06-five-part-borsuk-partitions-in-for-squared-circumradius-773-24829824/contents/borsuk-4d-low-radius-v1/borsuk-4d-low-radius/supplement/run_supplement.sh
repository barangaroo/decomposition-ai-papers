#!/usr/bin/env bash
# Exact checks for Part II (Theorems 5, 7, 10, 11, 12, Corollary 8 and Proposition 13 of the paper).
# Run from the archive root: bash supplement/run_supplement.sh
# Python 3 standard library and clang++ (C++17) only. set -e: any failed assertion stops the run.
set -euo pipefail
cd "$(dirname "$0")"
PY="python3 -X dev"   # never -O: the checks are assertions
step(){ echo "== $*"; }

step "[S1] Theorem 5 (cylinder extremizers): five-ball cover, first program"
( cd cylinder && time $PY cylinder_join.py )
step "[S2] Theorem 5: separately written three-variable elimination"
( cd cylinder && time $PY join_referee.py )

step "[S3] Theorem 7 (ten midpoints): supporting-plane cone subdivision"
( cd midpoints && time $PY check.py )
step "[S4] Theorem 7: cubical-chart replay (C++17, signed 128-bit)"
clang++ -O2 -std=c++17 -Wall -Wextra -Werror midpoints/replay.cpp -o midpoints/replay
( cd midpoints && time ./replay )

step "[S5] Corollary 8 (second proof), all ten neighbourhoods met: enlarged radius 127/125, both programs"
( cd midpoints && time $PY check.py --enlarged && time ./replay --enlarged )
step "[S6] Corollary 8 (second proof), a neighbourhood missed: vertex enumeration and Cramer replay (q <= 321/1000)"
( cd midpoints && time $PY missing_anchor.py && time $PY replay_missing.py )
step "[S7] Lemma 9 (r >= 321/1000): original arithmetic and independent box replay"
( cd regular_contact && time $PY threshold_check.py && time $PY threshold_replay.py )

step "[S8] Theorem 10 (twelve distance intervals)"
( cd five_anchors && time $PY check.py )
step "[S9] Theorem 11 (regular simplex in the hull): cone checks and inner region q <= 0.36 (two programs)"
( cd five_anchors && time $PY spikes.py && time $PY replay_low.py && time $PY missing_anchor_360.py && $PY example.py )

step "[S10] Theorem 12 (graph width): constants and the extremal Gram matrix"
( cd graph_width && time $PY check.py )
step "[S11] Proposition 13: exact attainment of T_n(r) for n = 4..8"
( cd deletion_radius && time $PY attainment_check.py )

step "[S12] Mutation tests (each must fail)"
mut(){ local name="$1"; shift; set +e; "$@" >/dev/null 2>&1; local ec=$?; set -e; echo "  $name: exit=$ec"; [ "$ec" -ne 0 ]; }
tmp="$(mktemp -d)"
cp -R cylinder midpoints regular_contact "$tmp"/
awk 'NR==1{$5=$5+2000;$9=$9+2000;$13=$13+2000} {print}' cylinder/JOIN-CENTERS.txt > "$tmp/cylinder/JOIN-CENTERS.txt"
mut "first-band centres moved by 0.02 along z (first program)" bash -c "cd '$tmp/cylinder' && python3 cylinder_join.py"
mut "first-band centres moved by 0.02 along z (second program)" bash -c "cd '$tmp/cylinder' && python3 join_referee.py"
sed 's/(6639, 146, -1492, 1496, 182)/(6639, 146, -1492, 1495, 183)/' midpoints/check.py > "$tmp/midpoints/check.py"
mut "midpoint rotation perturbed" bash -c "cd '$tmp/midpoints' && python3 check.py"
sed 's|R0 = F(321, 1000)|R0 = F(320, 1000)|' regular_contact/threshold_replay.py > "$tmp/regular_contact/threshold_replay.py"
mut "Lemma 9 replay below its range" python3 "$tmp/regular_contact/threshold_replay.py"
rm -rf "$tmp"
echo "SUPPLEMENT: ALL STEPS EXITED 0"
