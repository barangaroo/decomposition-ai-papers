#!/usr/bin/env bash
# One-command check of the certificate suite.
# Needs: python3 (standard library only) and a C++20 compiler.
# Optional: Lean 4 (elan/lake) with Mathlib already fetched under ../lean/.lake;
# if that is missing the Lean step is skipped with a message.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
SUITE="$ROOT/data/jsr_suite.json"

echo "== [1/3] Verifier V1 (Python 3, exact Fraction arithmetic) =="
python3 -I -B "$HERE/verify_jsr_py.py" "$SUITE"

echo
echo "== [2/3] Verifier V2 (C++20, own big-integer and rational arithmetic) =="
CXX_BIN=""
for cand in "${CXX:-}" c++ clang++ g++; do
  if [ -n "$cand" ] && command -v "$cand" >/dev/null 2>&1; then CXX_BIN="$cand"; break; fi
done
if [ -z "$CXX_BIN" ]; then
  echo "[FAIL] no C++ compiler found (tried \$CXX, c++, clang++, g++)" >&2
  exit 1
fi
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
"$CXX_BIN" -std=c++20 -O2 "$HERE/verify_jsr_cpp.cpp" -o "$TMP/verify_jsr_cpp"
"$TMP/verify_jsr_cpp" "$SUITE"

echo
echo "== [3/3] Lean 4 (optional) =="
if grep -rnE '(^|[^A-Za-z0-9_`])(sorry|native_decide)([^A-Za-z0-9_`]|$)' \
     "$ROOT/lean/X56JSR" "$ROOT/lean/X56JSR.lean"; then
  echo "[FAIL] 'sorry' or 'native_decide' token found in the Lean sources" >&2
  exit 1
fi
echo "  [PASS] no 'sorry' / 'native_decide' token in lean/X56JSR*.lean (text scan)"
if command -v lake >/dev/null 2>&1 && [ -d "$ROOT/lean/.lake/packages/mathlib" ]; then
  ( cd "$ROOT/lean" && lake build && lake env lean --run audit_axioms.lean )
else
  echo "  [SKIPPED] Lean build: 'lake' not on PATH or Mathlib not fetched."
  echo "            To run it: cd lean && lake exe cache get && lake build \\"
  echo "                       && lake env lean --run audit_axioms.lean"
  echo "            (toolchain and Mathlib commit are pinned in lean/)."
fi

echo
echo "== DONE: both verifiers passed on all 14 certificates =="
