#!/usr/bin/env bash
# One-command check of the package. Needs python3 (standard library only), a C++20 compiler,
# and elan/lake for the Lean step (Lean 4.34.1 is fetched from lean/lean-toolchain).
# The Lean build writes lean/.lake; everything else goes to a temporary directory.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG="$(dirname "$HERE")"
CXX="${CXX:-c++}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
export PYTHONDONTWRITEBYTECODE=1
CERT="$PKG/data/x82_spin_bounds.json"

echo "== pyrochlore-kagome-lower-bounds: verification =="
echo "[1/3] Verifier V1 (Python, integers and fractions only; ~110 s)"
python3 -I "$HERE/verifier_v1_py.py" "$CERT" --with-tampers
echo "[2/3] Verifier V2 (C++20 re-implementation of V1; ~70 s)"
"$CXX" -std=c++20 -O2 "$HERE/verifier_v2_cpp.cpp" -o "$WORK/verifier_v2_cpp"
"$WORK/verifier_v2_cpp" "$CERT" --with-tampers
echo "[3/3] Lean build and axiom audit (~75 s cold)"
( cd "$PKG/lean" && lake build && lake env lean --run audit_x82_axioms.lean ) | tee "$WORK/lean.log"
grep -q "ALL 20 TARGET THEOREMS VERIFIED" "$WORK/lean.log"
echo "== ALL CHECKS PASSED =="
