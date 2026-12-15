#!/usr/bin/env bash
# One-command check of the package.  Needs python3 (standard library) and a C++20 compiler.
# The Lean step runs only if `lake` is found; otherwise it is skipped with a message.
# Nothing is written inside the package: binaries and outputs go to a temporary directory.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG="$(dirname "$HERE")"
CXX="${CXX:-c++}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
export PYTHONDONTWRITEBYTECODE=1
same_json() { python3 -I -c 'import json,sys; sys.exit(0 if json.load(open(sys.argv[1]))==json.load(open(sys.argv[2])) else 1)' "$1" "$2"; }

echo "== hadwiger-symmetric-3d-v12: verification =="

echo "[1/8] No binary floating point in the two verifiers"
if grep -iE 'float|double' "$HERE/verify_x60_py.py" "$HERE/verify_x60_cpp.cpp" >/dev/null; then
  echo "FAIL: float/double token found"; exit 1; fi
echo "  PASS"

echo "[2/8] Compile verifier V2 and the search program (C++20)"
"$CXX" -std=c++20 -O2 -Wall -Wextra "$HERE/verify_x60_cpp.cpp" -o "$WORK/verify_x60_cpp"
"$CXX" -std=c++20 -O2 -Wall -Wextra "$HERE/search_x60_cpm.cpp" -o "$WORK/search_x60_cpm"
echo "  PASS"

echo "[3/8] Self-tests of V1 (Python) and V2 (C++): controls and tamper tests"
python3 -I "$HERE/verify_x60_py.py" --self-test
"$WORK/verify_x60_cpp" --self-test

echo "[4/8] Finite case tables T1-T5, two enumerators (enum_v12_dual.py)"
python3 -I "$HERE/enum_v12_dual.py" "$WORK/audit.json"
same_json "$WORK/audit.json" "$PKG/data/v12_combinatorial_audit.json" \
  && echo "  PASS: output equals data/v12_combinatorial_audit.json" || { echo "FAIL: audit json differs"; exit 1; }

echo "[5/8] Referee check: third recount of the tables and exact tests of the lemmas"
python3 -I "$HERE/referee_check.py" "$PKG/data/x60_benchmark_suite.json"

echo "[6/8] Benchmark suite: V1 and V2 on data/x60_benchmark_suite.json"
python3 -I "$HERE/verify_x60_py.py" --input "$PKG/data/x60_benchmark_suite.json" --output "$WORK/v1.json"
"$WORK/verify_x60_cpp" --input "$PKG/data/x60_benchmark_suite.json" --output "$WORK/v2.json"
python3 -I "$HERE/crosscheck.py" "$PKG/data/x60_benchmark_suite.json" "$WORK/v1.json" "$WORK/v2.json"
same_json "$WORK/v1.json" "$PKG/data/v1_verified_results.json" && same_json "$WORK/v2.json" "$PKG/data/v2_verified_results.json" \
  && echo "  PASS: outputs equal data/v1_verified_results.json and data/v2_verified_results.json" \
  || { echo "FAIL: verifier output differs from stored results"; exit 1; }

echo "[7/8] Deterministic search (evidence for the conjecture only; one program, exact integers)"
"$WORK/search_x60_cpm" "$WORK/search.json"
same_json "$WORK/search.json" "$PKG/data/search_x60_results.json" \
  && echo "  PASS: output equals data/search_x60_results.json" || { echo "FAIL: search json differs"; exit 1; }
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); print("  bodies:", d["total_valid_symmetric_non_parallelepipeds"], " exceptions:", d["exceptions_cpm_ge_8_or_c_ge_7"], " joint (c,c_pm):", d["joint_c_cpm_histogram"])' "$WORK/search.json"

echo "[8/8] Lean 4 kernel check of the five case tables (lean/X60Lean.lean)"
if grep -nE '\bsorry\b|native_decide' "$PKG/lean/X60Lean.lean" | grep -vE 'zero `sorry`, zero `native_decide`'; then
  echo "FAIL: sorry or native_decide used in X60Lean.lean"; exit 1; fi
LAKE=""
if command -v lake >/dev/null 2>&1; then LAKE="$(command -v lake)"
elif [ -x "$HOME/.elan/bin/lake" ]; then LAKE="$HOME/.elan/bin/lake"; fi
if [ -n "$LAKE" ]; then
  mkdir "$WORK/lean"
  cp "$PKG/lean/X60Lean.lean" "$PKG/lean/lakefile.lean" "$PKG/lean/lean-toolchain" "$PKG/lean/lake-manifest.json" "$WORK/lean/"
  (cd "$WORK/lean" && "$LAKE" build 2>&1) | sed -e "s|$WORK|<tmp>|g" -e "s|$HOME|<home>|g" | tee "$WORK/lean.log"
  n=$(grep -cE "depends on axioms|does not depend on any axioms" "$WORK/lean.log" || true)
  if [ "$n" -ne 5 ] || grep -q "sorryAx\|error" "$WORK/lean.log"; then echo "FAIL: Lean check"; exit 1; fi
  echo "  PASS: lake build succeeded; 5 theorems, axioms listed above"
else
  echo "  SKIPPED: lake not found. To run it: install Lean 4 (elan), then 'cd lean && lake build'."
fi

echo "== ALL CHECKS PASSED =="
