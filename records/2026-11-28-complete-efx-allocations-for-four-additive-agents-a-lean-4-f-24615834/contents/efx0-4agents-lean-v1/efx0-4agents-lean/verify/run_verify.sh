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
CERT="$PKG/data/x76_efx_certs.json"

echo "== efx0-4agents-lean: verification =="
echo "[1/5] Lean build (no Mathlib)"
( cd "$PKG/lean" && lake build )
echo "[2/5] Lean axiom audit (expect: 46/46 theorems audited | bad=false)"
( cd "$PKG/lean" && lake env lean --run audit_x76_axioms.lean ) | tee "$WORK/audit.log"
grep -q "46/46 theorems audited | bad=false" "$WORK/audit.log"
echo "[3/5] Certificate verifier V1 (Python, integers and fractions)"
python3 -I "$HERE/verifier_v1_py.py" "$CERT" --with-tampers
echo "[4/5] Certificate verifier V2 (C++20 port of V1)"
"$CXX" -std=c++20 -O2 "$HERE/verifier_v2_cpp.cpp" -o "$WORK/verifier_v2_cpp"
"$WORK/verifier_v2_cpp" "$CERT" --with-tampers
echo "[5/5] Independent brute-force EFX_0 counter"
python3 -I "$HERE/count_efx0.py" "$CERT"
echo "== ALL CHECKS PASSED =="
