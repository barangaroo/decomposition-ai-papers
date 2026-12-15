#!/usr/bin/env bash
# Deterministic one-command end-to-end verification runner for:
#   02_DISCOVERIES/campaigns/genomic-neural-compression-dec06/
#
# Exits non-zero immediately on ANY build, axiom, theorem, tamper, red-team,
# baseline, 5-seed audit, or clean-room reconstruction failure.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"

export PYTORCH_ENABLE_MPS_FALLBACK=0
export PATH="$HOME/.elan/bin:$PATH"

PY="${PY:-$ROOT/.venv/bin/python}"
if [[ ! -x "$PY" ]]; then
  echo "ERROR: no Python at $PY (create .venv per README.md or set PY=/path/to/python)" >&2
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
  SUMMARY_LINES+=("$(printf '  [OK] %-54s (%6ss)' "$label" "$dt")")
}

# ----------------------------------------------------------------------------
# 1. Core-Lean 4 Clean Build & Transitive Axiom Audit (19/19 theorems)
# ----------------------------------------------------------------------------
run_lean_stage() {
  (
    cd "$ROOT/02_lean_proofs"
    lake clean
    lake build
    local audit_out
    audit_out="$(lake env lean --run audit_genomic_axioms.lean)"
    echo "$audit_out"
    grep -Fq "All 19/19 theorems verified: 0 sorryAx, 0 ofReduceBool, 0 trustCompiler." <<< "$audit_out" || {
      echo "ERROR: Lean axiom audit did not emit expected 19/19 zero-sorry verification line." >&2
      exit 1
    }
  )
}
run_step "1. Core-Lean 4 clean build + 19/19 axiom audit" run_lean_stage

# ----------------------------------------------------------------------------
# 2. Theoretical Python Verifiers (Thm 1, Thm 3, End-to-End, Prop 4)
# ----------------------------------------------------------------------------
run_step "2a. verify_theorem1_tt_separation.py" "$PY" "$ROOT/02_theory_prototypes/verify_theorem1_tt_separation.py"
run_step "2b. verify_theorem3_spectral_trichotomy.py" "$PY" "$ROOT/02_theory_prototypes/verify_theorem3_spectral_trichotomy.py"
run_step "2c. verify_end_to_end_separation.py" "$PY" "$ROOT/02_theory_prototypes/verify_end_to_end_separation.py"
run_step "2d. verify_prop4_rope_commutant.py" "$PY" "$ROOT/02_theory_prototypes/verify_prop4_rope_commutant.py"

# ----------------------------------------------------------------------------
# 3. Anti-Cheat & Campaign Audit Suites
# ----------------------------------------------------------------------------
run_step "3a. harness/bit_accounting.py --selftest" "$PY" "$ROOT/harness/bit_accounting.py" --selftest
run_step "3b. verify/test_bit_accounting_tamper.py" "$PY" "$ROOT/verify/test_bit_accounting_tamper.py" --audit-harness "$ROOT/harness/bit_accounting.py"

run_redteam_and_assert() {
  "$PY" "$ROOT/verify/audit_harness_redteam.py"
  "$PY" - "$ROOT/verify/harness_redteam_report.json" << 'EOF'
import json, sys
rep = json.loads(open(sys.argv[1], encoding="utf-8").read())
exploits = rep.get("exploits", [])
assert len(exploits) >= 11, f"Expected >= 11 exploits (E1-E9, E11, E11b), found {len(exploits)}"
bypassed = [e["exploit_id"] for e in exploits if e.get("bypassed_bit_accounting")]
assert not bypassed, f"RED-TEAM FAILURE: exploits bypassed bit accounting: {bypassed}"
print(f"Verified 0/{len(exploits)} red-team exploits bypassed harness/bit_accounting.py.")
EOF
}
run_step "3c. verify/audit_harness_redteam.py (0/11 bypassed)" run_redteam_and_assert
run_step "3d. verify/audit_baseline_pareto.py (361/361)" "$PY" "$ROOT/verify/audit_baseline_pareto.py"
run_step "3e. verify/audit_5seed_and_fno.py (180/180)" "$PY" "$ROOT/verify/audit_5seed_and_fno.py"
run_step "3f. verify/audit_matched_controls.py (150/150)" "$PY" "$ROOT/verify/audit_matched_controls.py"
run_step "3g. verify/audit_spectral_5seed.py (90/90)" "$PY" "$ROOT/verify/audit_spectral_5seed.py"
run_step "3h. verify/audit_morpho_5seed.py (165/165)" "$PY" "$ROOT/verify/audit_morpho_5seed.py"

# ----------------------------------------------------------------------------
# 4. Morpho Clean-Room End-to-End Mechanism Replay
# ----------------------------------------------------------------------------
run_step "4. experiments/morpho/test_mechanisms_cleanroom.py" "$PY" "$ROOT/experiments/morpho/test_mechanisms_cleanroom.py"

# ----------------------------------------------------------------------------
# 5. Live Clean-Room Subprocess Replay of All 4 Standalone Winning Decoders
# ----------------------------------------------------------------------------
run_step "5. harness/verify_live_decoders.py (4/4 decoders, 10/10)" "$PY" "$ROOT/harness/verify_live_decoders.py"

# ----------------------------------------------------------------------------
# 6. Final Verification Summary
# ----------------------------------------------------------------------------
T_TOTAL_END="$(now_sec)"
DT_TOTAL="$(elapsed_sec "$T_TOTAL_START" "$T_TOTAL_END")"

echo ""
echo "========================================================================"
echo "ALL VERIFICATION STAGES SUCCEEDED (${#SUMMARY_LINES[@]}/${#SUMMARY_LINES[@]})"
echo "========================================================================"
for line in "${SUMMARY_LINES[@]}"; do
  echo "$line"
done
echo "------------------------------------------------------------------------"
printf "  Total wall-clock time: %ss | PYTORCH_ENABLE_MPS_FALLBACK=%s\n" "$DT_TOTAL" "$PYTORCH_ENABLE_MPS_FALLBACK"
echo "========================================================================"
