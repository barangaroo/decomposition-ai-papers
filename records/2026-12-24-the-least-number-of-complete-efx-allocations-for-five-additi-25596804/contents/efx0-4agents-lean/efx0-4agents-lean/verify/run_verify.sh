#!/usr/bin/env bash
# One-command check of the package. Needs elan/lake (Lean 4.34.1 is fetched from lean/lean-toolchain),
# python3 (standard library only) and a C++20 compiler.
# The Lean build writes lean/.lake; everything else goes to a temporary directory.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG="$(dirname "$HERE")"
CXX="${CXX:-c++}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
export PYTHONDONTWRITEBYTECODE=1
CERT="$PKG/data/efx_certs.json"

echo "== efx0-4agents-lean (version 2): verification =="
echo "[1/7] Lean build (no Mathlib)"
( cd "$PKG/lean" && lake build > "$WORK/lake_build.log" 2>&1 ) || { cat "$WORK/lake_build.log"; exit 1; }
echo "lake build finished without errors (its progress output is not printed: it varies between runs)"
echo "[2/7] Lean axiom audit (expect: 46/46 theorems audited | bad=false)"
( cd "$PKG/lean" && lake env lean --run audit_axioms.lean ) | tee "$WORK/audit.log"
grep -q "46/46 theorems audited | bad=false" "$WORK/audit.log"
echo "[3/7] Certificate verifier V1 (Python, integers and fractions)"
python3 -I "$HERE/verifier_v1_py.py" "$CERT" --with-tampers
echo "[4/7] Certificate verifier V2 (C++20 port of V1)"
"$CXX" -std=c++20 -O2 "$HERE/verifier_v2_cpp.cpp" -o "$WORK/verifier_v2_cpp"
"$WORK/verifier_v2_cpp" "$CERT" --with-tampers
echo "[5/7] Independent brute-force EFX_0 counter"
python3 -I "$HERE/count_efx0.py" "$CERT"
echo "[6/7] Five agents, seven goods: exhaustive count (bundles, every removal)"
python3 -I "$HERE/count_five_seven.py" "$PKG/data/five_seven.json"
echo "[7/7] Five agents, seven goods: separately written bitmask count"
python3 -I "$HERE/count_five_seven_masks.py" "$PKG/data/five_seven.json"
echo "== ALL CHECKS PASSED =="
