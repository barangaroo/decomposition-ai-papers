#!/usr/bin/env bash
# run_verify.sh -- one-command verification for the package gd-obsf-local-optimality.
#
# Usage (from anywhere):   bash verify/run_verify.sh
#
# Required: python3 (standard library only) and a C++20 compiler (c++, clang++ or g++;
#           override with CXX=...).
# Optional: Lean 4 (lake) with Mathlib already fetched under lean/.lake/packages.
#           The Lean step is skipped with a message when that is not available.
#           Set RUN_LEAN=1 to force it (lake will then download Mathlib; several GB),
#           or RUN_LEAN=0 to skip it unconditionally.
#
# Steps:
#   1. source hygiene: no floating-point types in either verifier, no sorry/native_decide in Lean
#   2. verifier V1 (Python, exact rationals and number fields) on data/
#   3. verifier V2 (C++20, own big integers and number fields) on data/
#   4. Lean 4 build and axiom audit (optional)

set -euo pipefail

VERIFY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG_DIR="$(cd "$VERIFY_DIR/.." && pwd)"
cd "$PKG_DIR"

echo "=== gd-obsf-local-optimality: verification run ==="
echo "python: $(python3 --version 2>&1)"

echo ""
echo "--- [1/4] source hygiene ---"
python3 -I - <<'PYEOF'
import ast, pathlib, re, sys

py_src = pathlib.Path("verify/verify_obsf_py.py").read_text(encoding="utf-8")
forbidden = {"float", "complex", "Decimal", "math", "cmath", "numpy", "scipy", "sympy"}
for node in ast.walk(ast.parse(py_src)):
    if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
        sys.exit(f"[FAIL] float literal in verify_obsf_py.py line {node.lineno}")
    if isinstance(node, ast.Name) and node.id in forbidden:
        sys.exit(f"[FAIL] forbidden identifier {node.id!r} in verify_obsf_py.py line {node.lineno}")
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        mods = [a.name.split(".")[0] for a in node.names]
        if isinstance(node, ast.ImportFrom) and node.module:
            mods.append(node.module.split(".")[0])
        for m in mods:
            if m in forbidden:
                sys.exit(f"[FAIL] forbidden import {m!r} in verify_obsf_py.py line {node.lineno}")

cpp_src = pathlib.Path("verify/verify_obsf_cpp.cpp").read_text(encoding="utf-8")
cpp_src = re.sub(r"//.*", "", cpp_src)
cpp_src = re.sub(r'"(?:\\.|[^"\\])*"', '""', cpp_src)
for tok in ("float", "double", "cmath", "math.h", "strtod", "stod", "stof"):
    if re.search(rf"\b{re.escape(tok)}\b", cpp_src):
        sys.exit(f"[FAIL] forbidden token {tok!r} in verify_obsf_cpp.cpp")

lean_files = sorted(pathlib.Path("lean/ObsfN4").glob("*.lean")) + [pathlib.Path("lean/ObsfN4.lean")]
pat = re.compile(r"(^|[^A-Za-z0-9_`])(sorry|native_decide)([^A-Za-z0-9_`]|$)")
for lf in lean_files:
    for ln, line in enumerate(lf.read_text(encoding="utf-8").splitlines(), 1):
        if pat.search(line):
            sys.exit(f"[FAIL] sorry/native_decide token in {lf} line {ln}")

print("[PASS] no floating-point code in either verifier; no sorry/native_decide token in the Lean sources")
PYEOF

echo ""
echo "--- [2/4] verifier V1 (Python 3, standard library) ---"
python3 -I verify/verify_obsf_py.py data

echo ""
echo "--- [3/4] verifier V2 (C++20) ---"
CXX_BIN="${CXX:-}"
if [ -z "$CXX_BIN" ]; then
  for cand in c++ clang++ g++; do
    if command -v "$cand" >/dev/null 2>&1; then CXX_BIN="$cand"; break; fi
  done
fi
if [ -z "$CXX_BIN" ] || ! command -v "$CXX_BIN" >/dev/null 2>&1; then
  echo "[FAIL] no C++ compiler found (tried c++, clang++, g++; set CXX=...)" >&2
  exit 1
fi
echo "compiler: $CXX_BIN ($("$CXX_BIN" --version 2>&1 | head -n 1))"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/obsf_verify.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT
"$CXX_BIN" -std=c++20 -O2 -Wall -Wextra verify/verify_obsf_cpp.cpp -o "$TMP_DIR/verify_obsf_cpp"
"$TMP_DIR/verify_obsf_cpp" data

echo ""
echo "--- [4/4] Lean 4 build and axiom audit (optional) ---"
LAKE_BIN=""
if command -v lake >/dev/null 2>&1; then
  LAKE_BIN="$(command -v lake)"
elif [ -x "${HOME:-}/.elan/bin/lake" ]; then
  LAKE_BIN="${HOME}/.elan/bin/lake"
fi
RUN_LEAN="${RUN_LEAN:-auto}"
LEAN_STATUS="skipped"
if [ "$RUN_LEAN" = "0" ]; then
  echo "[SKIP] Lean step disabled (RUN_LEAN=0)."
elif [ -z "$LAKE_BIN" ]; then
  echo "[SKIP] Lean step skipped: 'lake' not found. Install elan/Lean 4 to run it."
elif [ "$RUN_LEAN" != "1" ] && [ ! -d lean/.lake/packages/mathlib ]; then
  echo "[SKIP] Lean step skipped: Mathlib is not fetched (no lean/.lake/packages/mathlib)."
  echo "       To run it:  (cd lean && lake exe cache get)  and rerun, or set RUN_LEAN=1."
  echo "       A log of a real Lean run is in logs/lean_build_and_axiom_audit.log."
else
  ( cd lean && lake build && lake env lean --run audit_axioms.lean )
  LEAN_STATUS="passed"
fi

echo ""
echo "=== RESULT: V1 (Python) PASSED, V2 (C++) PASSED, Lean step: ${LEAN_STATUS} ==="
