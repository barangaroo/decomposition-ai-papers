#!/usr/bin/env bash
# Rerun every exact check in this archive. Requires Python (>= 3.9) with NumPy, and a C++17 compiler.
# The Python interpreter is $PYTHON if set, otherwise python3. Do not pass -O.
# Writes a 1.18 GB temporary table (deleted at the end). Exits non-zero on the first failure.
set -euo pipefail
PY="${PYTHON:-python3}"
HERE="$(cd "$(dirname "$0")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
step() { echo; echo "== $*"; }

step "Family bound and comparison numbers (Theorem 1, Table I)"
(cd "$HERE/family" && "$PY" family_check.py && "$PY" theta_floors_check.py)

step "Planar-slice certificates (Theorem 2): verifier 1, global part and all planar rows"
c++ -O3 -std=c++17 "$HERE/planar/plane_states.cpp" -o "$TMP/plane_states"
"$TMP/plane_states" > "$TMP/plane.bin" 2> "$TMP/plane_states.log"
(cd "$HERE/planar" && for n in 4 5 6; do "$PY" check_planar_certificate.py c9_power${n}_dual.json --table "$TMP/plane.bin"; done)
rm -f "$TMP/plane.bin"

step "Planar-slice certificates (Theorem 2): verifier 2, direct displacement enumeration and row-sequence census"
(cd "$HERE/planar" && "$PY" replay_planar_global.py c9_power4_dual.json c9_power5_dual.json c9_power6_dual.json)
c++ -O3 -std=c++17 "$HERE/planar/replay_planes.cpp" -o "$TMP/replay_planes"
(cd "$HERE/planar" && "$PY" -c 'import json;print(*json.load(open("c9_power4_dual.json"))["plane"]);print(*json.load(open("c9_power5_dual.json"))["plane"])') | "$TMP/replay_planes"
(cd "$HERE/planar" && "$PY" -c 'import json;print(*json.load(open("c9_power6_dual.json"))["plane"])') | "$TMP/replay_planes"

step "Planar-slice certificates: mutation test"
(cd "$HERE/planar" && "$PY" mutation_check.py)

step "Coupled lines (Theorem 5): verifier 1, multisets of labels, profile inequalities and all planar slices"
(cd "$HERE/c9_lines" && "$PY" check.py > "$TMP/lines_check.json" && cmp "$TMP/lines_check.json" expected_check.json && echo "verifier 1 output identical to expected_check.json")

step "Coupled lines (Theorem 5): verifier 2, all displacements in the cubic field and all row assignments"
(cd "$HERE/c9_lines" && "$PY" cross.py > "$TMP/lines_cross.json" && cmp "$TMP/lines_cross.json" expected_cross.json && echo "verifier 2 output identical to expected_cross.json")

step "Coupled lines (Theorem 5): incidence counts on explicit sets, base case and stress tests"
(cd "$HERE/c9_lines" && "$PY" micro_test.py && "$PY" micro_test.py --base && "$PY" stress.py)

step "Translation-invariant codes (Theorem 3): primary replays"
(cd "$HERE/symmetry" && "$PY" free_kernels.py && "$PY" orbit_mass.py && "$PY" free_duals_replay.py \
  && "$PY" replay_histograms.py && "$PY" replay_mixed.py && "$PY" replay_elementary.py)

step "Translation-invariant codes (Theorem 3): independent replays"
c++ -O2 -std=c++17 "$HERE/symmetry/independent_histograms.cpp" -o "$TMP/independent_histograms"
(cd "$HERE/symmetry" && "$PY" independent_duals.py && "$TMP/independent_histograms" < histogram-facets.txt \
  && "$PY" independent_census.py)

echo; echo "All checks completed without assertion failures."
