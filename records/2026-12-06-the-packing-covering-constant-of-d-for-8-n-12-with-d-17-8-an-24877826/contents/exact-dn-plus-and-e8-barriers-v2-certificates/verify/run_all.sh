#!/bin/sh
# Runs all six verification programs; stops at the first nonzero exit (set -e).
set -eu
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
mkdir -p logs build
CXX="${CXX:-c++}"

run() {  # run <label> <log> <command...>
    label="$1"; log="$2"; shift 2
    echo "=== $label ==="
    start=$(date +%s)
    "$@" > "logs/$log" 2>&1 || { status=$?; cat "logs/$log"; echo "FAILED: $label (exit $status)"; exit "$status"; }
    end=$(date +%s)
    cat "logs/$log"
    echo "exit 0, wall time $((end - start)) s"
}

run "[1/6] covering radius of D_n^+, vertex enumeration from the simplex (Python)" covering_radius_vrep_py.log \
    python3 -I verify/verify_covering_radius_vrep.py
"$CXX" -O2 -std=c++20 -Wall -Wextra -Werror verify/verify_covering_radius_hrep.cpp -o build/covering_radius_hrep
run "[2/6] covering radius of D_n^+, vertex enumeration from inequalities (C++)" covering_radius_hrep_cpp.log \
    ./build/covering_radius_hrep
run "[3/6] D_n^+ lower bounds (from version 1) (Python)" verify_dn_plus_py.log \
    python3 -I verify/verify_dn_plus_obstruction.py
"$CXX" -O3 -std=c++20 -Wall -Wextra -Werror verify/verify_dn_plus_obstruction.cpp -o build/verify_dn_plus_cpp
run "[4/6] D_n^+ lower bounds (from version 1) (C++)" verify_dn_plus_cpp.log ./build/verify_dn_plus_cpp
run "[5/6] whole-cell E_8 colourings (from version 1) (Python)" verify_8d_floor_py.log \
    python3 -I verify/verify_8d_floor_py.py
"$CXX" -O3 -std=c++20 -Wall -Wextra -Werror verify/verify_8d_floor_cpp.cpp -o build/verify_8d_floor_cpp
run "[6/6] whole-cell E_8 colourings (from version 1) (C++)" verify_8d_floor_cpp.log ./build/verify_8d_floor_cpp

echo "All six programs exited with status 0."
