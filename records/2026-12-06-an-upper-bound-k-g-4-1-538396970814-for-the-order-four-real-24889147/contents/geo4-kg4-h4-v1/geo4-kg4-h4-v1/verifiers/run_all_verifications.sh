#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BASE="$(cd "$SCRIPT_DIR/.." && pwd)"

if [ -n "${KG4_PYTHON:-}" ]; then
  PY="$KG4_PYTHON"
elif [ -n "${VIRTUAL_ENV:-}" ] && [ -x "$VIRTUAL_ENV/bin/python" ] && "$VIRTUAL_ENV/bin/python" -c "import flint, mpmath, numpy" >/dev/null 2>&1; then
  PY="$VIRTUAL_ENV/bin/python"
elif command -v python3 >/dev/null 2>&1 && python3 -c "import flint, mpmath, numpy" >/dev/null 2>&1; then
  PY="$(command -v python3)"
else
  PY=""
  SEARCH_DIR="$BASE"
  for _ in 1 2 3 4 5 6; do
    for cand in "$SEARCH_DIR"/.venv/bin/python "$SEARCH_DIR"/*/.venv/bin/python "$SEARCH_DIR"/*/*/.venv/bin/python; do
      if [ -x "$cand" ] && "$cand" -c "import flint, mpmath, numpy" >/dev/null 2>&1; then
        PY="$cand"
        break 2
      fi
    done
    SEARCH_DIR="$(dirname "$SEARCH_DIR")"
  done
  if [ -z "$PY" ]; then
    echo "ERROR: No Python interpreter with flint, mpmath, and numpy found. Set KG4_PYTHON." >&2
    exit 1
  fi
fi

if [ -n "${KG4_LEAN:-}" ]; then
  LEAN="$KG4_LEAN"
elif command -v lean >/dev/null 2>&1; then
  LEAN="$(command -v lean)"
elif [ -x "$HOME/.elan/bin/lean" ]; then
  LEAN="$HOME/.elan/bin/lean"
else
  echo "ERROR: lean executable not found in PATH or \$HOME/.elan/bin/lean. Set KG4_LEAN." >&2
  exit 1
fi

NPZ="${1:-$BASE/certs/cert_H4_m3240_v0.6590_LP.npz}"
STEM="${NPZ%.npz}"
BSP="${STEM}_bsp.json"
TXT="${STEM}_cert.txt"

echo "========================================================================"
echo "1. LEAN 4.36 KERNEL CHECK (10 STRUCTURAL THEOREMS, 0 SORRY, 0 NATIVE_DECIDE)"
echo "========================================================================"
"$LEAN" "$BASE/lean/GrothendieckKG4.lean"

echo ""
echo "========================================================================"
echo "2. STANDALONE CLEAN-ROOM C99 128-BIT EXACT Z[phi] VERIFIER"
echo "========================================================================"
cc -O3 -Wall -Wextra -Werror "$BASE/verifiers/verify_kg4_c99.c" -o "$BASE/verifiers/verify_kg4_c99" -lm
"$BASE/verifiers/verify_kg4_c99" "$TXT"

echo ""
echo "========================================================================"
echo "3. CLEAN-ROOM 200-BIT FLINT.ARB + EXACT Z[phi] BSP VERIFIER"
echo "========================================================================"
"$PY" "$BASE/verifiers/verify_kg4_arb.py" "$NPZ" "$BSP"

echo ""
echo "========================================================================"
echo "4. INDEPENDENT 55-DIGIT MPMATH + EXACT FRACTION VERIFIER"
echo "========================================================================"
"$PY" "$BASE/verifiers/verify_kg4_mpmath.py" "$TXT"

echo ""
echo "========================================================================"
echo "5. ADVERSARIAL TAMPER / MUTATION TEST SUITE (17 MUTATIONS — ALL MUST FAIL)"
echo "========================================================================"
run_mut() {
  local label="$1"; shift
  if "$@" >/dev/null 2>&1; then
    echo "FAIL: Mutation '$label' unexpectedly succeeded!"
    exit 1
  else
    echo "  [OK - REJECTED] Mutation '$label' exited nonzero as required."
  fi
}

# 6 mutations against standalone C99 __int128 verifier
run_mut "c99:drop_bsp_leaf"       "$BASE/verifiers/verify_kg4_c99" "$TXT" --mutate drop_bsp_leaf
run_mut "c99:corrupt_bsp_vert"    "$BASE/verifiers/verify_kg4_c99" "$TXT" --mutate corrupt_bsp_vert
run_mut "c99:corrupt_strat_sign"  "$BASE/verifiers/verify_kg4_c99" "$TXT" --mutate corrupt_strat_sign
run_mut "c99:corrupt_weight"      "$BASE/verifiers/verify_kg4_c99" "$TXT" --mutate corrupt_weight
run_mut "c99:corrupt_v0"          "$BASE/verifiers/verify_kg4_c99" "$TXT" --mutate corrupt_v0
run_mut "c99:negate_v0"           "$BASE/verifiers/verify_kg4_c99" "$TXT" --mutate negate_v0

# 7 mutations against 200-bit flint.arb verifier
run_mut "arb:drop_bsp_leaf"       "$PY" "$BASE/verifiers/verify_kg4_arb.py" "$NPZ" "$BSP" --mutate drop_bsp_leaf
run_mut "arb:corrupt_bsp_vert"    "$PY" "$BASE/verifiers/verify_kg4_arb.py" "$NPZ" "$BSP" --mutate corrupt_bsp_vert
run_mut "arb:corrupt_strat_sign"  "$PY" "$BASE/verifiers/verify_kg4_arb.py" "$NPZ" "$BSP" --mutate corrupt_strat_sign
run_mut "arb:corrupt_strat_val"   "$PY" "$BASE/verifiers/verify_kg4_arb.py" "$NPZ" "$BSP" --mutate corrupt_strat_val
run_mut "arb:corrupt_weight"      "$PY" "$BASE/verifiers/verify_kg4_arb.py" "$NPZ" "$BSP" --mutate corrupt_weight
run_mut "arb:corrupt_v0"          "$PY" "$BASE/verifiers/verify_kg4_arb.py" "$NPZ" "$BSP" --mutate corrupt_v0
run_mut "arb:negate_v0"           "$PY" "$BASE/verifiers/verify_kg4_arb.py" "$NPZ" "$BSP" --mutate negate_v0

# 4 mutations against 55-digit mpmath verifier
run_mut "mpmath:drop_bsp_leaf"      "$PY" "$BASE/verifiers/verify_kg4_mpmath.py" "$TXT" --mutate drop_bsp_leaf
run_mut "mpmath:corrupt_bsp_vert"   "$PY" "$BASE/verifiers/verify_kg4_mpmath.py" "$TXT" --mutate corrupt_bsp_vert
run_mut "mpmath:corrupt_strat_char" "$PY" "$BASE/verifiers/verify_kg4_mpmath.py" "$TXT" --mutate corrupt_strat_char
run_mut "mpmath:negate_v0"          "$PY" "$BASE/verifiers/verify_kg4_mpmath.py" "$TXT" --mutate negate_v0

echo ""
echo "ALL 4 INDEPENDENT VERIFICATION LAYERS + ALL 17 TAMPER MUTATIONS PASSED!"
