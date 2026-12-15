#!/usr/bin/env bash
# Master deterministic one-command verification runner for Phase 2:
#   02_DISCOVERIES/campaigns/genomic-neural-compression-dec06/phase2/
#
# Exits non-zero immediately on ANY Lean build, axiom audit, infra selftest,
# infra red-team, or Stream 1-4 Round 1/Round 2 live GMDL02 verification failure.
set -euo pipefail

P2_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$P2_DIR/.." && pwd)"
cd "$ROOT"

export PYTORCH_ENABLE_MPS_FALLBACK=0
export PATH="$HOME/.elan/bin:$PATH"

PY="$ROOT/.venv/bin/python"
if [[ ! -x "$PY" ]]; then
  echo "ERROR: Expected campaign virtualenv Python at $PY" >&2
  exit 1
fi
if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found in PATH (checked \$HOME/.elan/bin)" >&2
  exit 1
fi

now_sec() {
  "$PY" -c 'import time; print(f"{time.perf_counter():.3f}")'
}

elapsed_sec() {
  "$PY" -c "print(f'{float($2) - float($1):.2f}')"
}

declare -a SUMMARY_LINES=()
T_TOTAL_START="$(now_sec)"

run_step() {
  local label="$1"
  shift
  echo ""
  echo "========================================================================"
  echo "[STEP] $label"
  echo "========================================================================"
  local t0 t1 dt
  t0="$(now_sec)"
  "$@"
  t1="$(now_sec)"
  dt="$(elapsed_sec "$t0" "$t1")"
  SUMMARY_LINES+=("$(printf '  [OK] %-56s (%6ss)' "$label" "$dt")")
}

# ----------------------------------------------------------------------------
# 1. Core-Lean 4 Clean Rebuild + 55/55 Phase 2 Transitive Axiom Audit
# ----------------------------------------------------------------------------
run_lean_p2_stage() {
  (
    cd "$P2_DIR/lean_proofs"
    lake clean
    lake build
    local audit_out
    audit_out="$(lake env lean --run audit_p2_axioms.lean)"
    echo "$audit_out"
    grep -Fq "All 55/55 Phase 2 theorems verified: 0 sorryAx, 0 ofReduceBool, 0 trustCompiler." <<< "$audit_out" || {
      echo "ERROR: Phase 2 Lean axiom audit did not emit expected 55/55 zero-sorry verification line." >&2
      exit 1
    }
  )
}
run_step "1. Core-Lean 4 clean build + 55/55 P2 axiom audit" run_lean_p2_stage

# ----------------------------------------------------------------------------
# 2. Phase 2 Infra Self-Test & Adversarial Red-Team Suite
# ----------------------------------------------------------------------------
run_step "2a. phase2/infra/run_selftest.py (MPS)" "$PY" "$P2_DIR/infra/run_selftest.py"
run_step "2b. phase2/audit/redteam_p2_infra.py" "$PY" "$P2_DIR/audit/redteam_p2_infra.py"

# ----------------------------------------------------------------------------
# 3. Stream 1 (Algebraic) Live GMDL02 Verifier
# ----------------------------------------------------------------------------
run_step "3. Stream 1 verify_p2_stream1_gmdl02.py" "$PY" "$P2_DIR/stream1_algebraic/verify_p2_stream1_gmdl02.py"

# ----------------------------------------------------------------------------
# 4. Stream 2 (Spectral/Operator) Live Round 1 & Round 2 Verifiers
# ----------------------------------------------------------------------------
run_step "4a. Stream 2 verify_stream2_round1.py" "$PY" "$P2_DIR/stream2_spectral_operator/verify_stream2_round1.py"
run_step "4b. Stream 2 round2 verify_round2.py" "$PY" "$P2_DIR/stream2_spectral_operator/round2_cross_pollination/verify_round2.py"

# ----------------------------------------------------------------------------
# 5. Stream 3 (Morpho/Plasticity) Live Round 1 & Round 2 Verifiers
# ----------------------------------------------------------------------------
run_step "5a. Stream 3 verify_stream3_p2_infra.py" "$PY" "$P2_DIR/stream3_morpho_plasticity/verify_stream3_p2_infra.py"
run_step "5b. Stream 3 round2 verify_r2_hybrid_c.py" "$PY" "$P2_DIR/stream3_morpho_plasticity/round2_cross_pollination/verify_r2_hybrid_c.py"

# ----------------------------------------------------------------------------
# 6. Stream 4 (Recursive/Topo) Live Round 1 & Round 2 Verifiers
# ----------------------------------------------------------------------------
run_step "6a. Stream 4 verify_stream4_round1.py" "$PY" "$P2_DIR/stream4_recursive_topo/verify_stream4_round1.py"
run_step "6b. Stream 4 round2 verify_stream4_round2.py" "$PY" "$P2_DIR/stream4_recursive_topo/round2_cross_pollination/verify_stream4_round2.py"

# ----------------------------------------------------------------------------
# 7. Final Verification Summary
# ----------------------------------------------------------------------------
T_TOTAL_END="$(now_sec)"
DT_TOTAL="$(elapsed_sec "$T_TOTAL_START" "$T_TOTAL_END")"

echo ""
echo "========================================================================"
echo "ALL PHASE 2 VERIFICATION STAGES SUCCEEDED (${#SUMMARY_LINES[@]}/${#SUMMARY_LINES[@]})"
echo "========================================================================"
for line in "${SUMMARY_LINES[@]}"; do
  echo "$line"
done
echo "------------------------------------------------------------------------"
printf "  Total wall-clock time: %ss | PYTORCH_ENABLE_MPS_FALLBACK=%s\n" "$DT_TOTAL" "$PYTORCH_ENABLE_MPS_FALLBACK"
echo "========================================================================"
