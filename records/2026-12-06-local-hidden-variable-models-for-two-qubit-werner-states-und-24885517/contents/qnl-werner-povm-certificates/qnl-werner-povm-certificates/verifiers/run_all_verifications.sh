#!/usr/bin/env bash
set -euo pipefail

BASE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PY="${PYTHON:-python3}"
LEAN="${LEAN:-lean}"

echo "========================================================================"
echo "1. LEAN 4.36 KERNEL CHECK (8 STRUCTURAL THEOREMS, ZERO SORRY, STD AXIOMS)"
echo "========================================================================"
"$LEAN" "$BASE/lean/QuantumNonlocalityProofs.lean"

echo ""
echo "========================================================================"
echo "2. STANDALONE C99 128-BIT EXACT Z[phi] EXHAUSTIVE COVER OF E(u3I)"
echo "========================================================================"
cc -O3 -Wall -Wextra "$BASE/verifiers/verify_crown1_exhaustive_zphi.c" -o "$BASE/verifiers/verify_crown1_exhaustive_zphi"
ORBITS_TXT="$BASE/verifiers/u3I_orbits_zphi.txt"
"$BASE/verifiers/verify_crown1_exhaustive_zphi" --dump-orbits "$ORBITS_TXT"

echo ""
echo "========================================================================"
echo "3. CLEAN-ROOM 200-BIT FLINT.ARB VERIFIER #1 (ALL THREE RESULTS)"
echo "========================================================================"
"$PY" "$BASE/verifiers/verify_crown1_arb.py" "$BASE/witnesses/witness_crown1_Step1_M116.npz" --c99-orbits "$ORBITS_TXT"
"$PY" "$BASE/verifiers/verify_crown1_arb.py" "$BASE/witnesses/witness_crown1_Step2_M176.npz" --c99-orbits "$ORBITS_TXT"
"$PY" "$BASE/verifiers/verify_crown1_arb.py" "$BASE/witnesses/witness_crown1_Step3_M236.npz" --c99-orbits "$ORBITS_TXT"
"$PY" "$BASE/verifiers/verify_crown2_arb.py" "$BASE/witnesses/witness_kg3_u3u3I_LP.npz"
"$PY" "$BASE/verifiers/verify_crown3_arb.py" "$BASE/witnesses/witness_w3_D20h_91_5r_v0_0.5250.npz"

echo ""
echo "========================================================================"
echo "4. INDEPENDENT 55-DIGIT MPMATH + EXACT FRACTION VERIFIER #2"
echo "========================================================================"
"$PY" "$BASE/verifiers/verify_all_mpmath_independent.py" \
  --crown1 "$BASE/witnesses/witness_crown1_Step3_M236.npz" \
  --crown2 "$BASE/witnesses/witness_kg3_u3u3I_LP.npz" \
  --crown3 "$BASE/witnesses/witness_w3_D20h_91_5r_v0_0.5250.npz"

echo ""
echo "========================================================================"
echo "5. ADVERSARIAL MUTATION TEST SUITE (EVERY MUTATION MUST EXIT NONZERO)"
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

run_mut "crown1:drop_orbit"         "$PY" "$BASE/verifiers/verify_crown1_arb.py" "$BASE/witnesses/witness_crown1_Step1_M116.npz" --mutate drop_orbit
run_mut "crown1:corrupt_step2_w"    "$PY" "$BASE/verifiers/verify_crown1_arb.py" "$BASE/witnesses/witness_crown1_Step1_M116.npz" --mutate corrupt_step2_weight
run_mut "crown1:corrupt_step3_st"   "$PY" "$BASE/verifiers/verify_crown1_arb.py" "$BASE/witnesses/witness_crown1_Step1_M116.npz" --mutate corrupt_step3_strat
run_mut "crown1:corrupt_step3_w"    "$PY" "$BASE/verifiers/verify_crown1_arb.py" "$BASE/witnesses/witness_crown1_Step1_M116.npz" --mutate corrupt_step3_weight
run_mut "crown2:corrupt_strat"      "$PY" "$BASE/verifiers/verify_crown2_arb.py" "$BASE/witnesses/witness_kg3_u3u3I_LP.npz" --mutate corrupt_strat
run_mut "crown2:corrupt_weight"     "$PY" "$BASE/verifiers/verify_crown2_arb.py" "$BASE/witnesses/witness_kg3_u3u3I_LP.npz" --mutate corrupt_weight
run_mut "crown3:corrupt_strat"      "$PY" "$BASE/verifiers/verify_crown3_arb.py" "$BASE/witnesses/witness_w3_D20h_91_5r_v0_0.5250.npz" --mutate corrupt_strat
run_mut "crown3:corrupt_id_slot"    "$PY" "$BASE/verifiers/verify_crown3_arb.py" "$BASE/witnesses/witness_w3_D20h_91_5r_v0_0.5250.npz" --mutate corrupt_id_slot
run_mut "crown3:corrupt_weight"     "$PY" "$BASE/verifiers/verify_crown3_arb.py" "$BASE/witnesses/witness_w3_D20h_91_5r_v0_0.5250.npz" --mutate corrupt_weight

echo ""
echo "ALL 4 INDEPENDENT VERIFICATION LAYERS + ALL 9 MUTATION TESTS COMPLETED CLEANLY."
