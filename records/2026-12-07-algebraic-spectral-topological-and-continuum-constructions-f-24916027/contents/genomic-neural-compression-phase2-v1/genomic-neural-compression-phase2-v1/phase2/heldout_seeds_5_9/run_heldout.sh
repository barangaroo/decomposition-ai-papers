#!/usr/bin/env bash
# Rerun all Phase 2 multi-seed suites on held-out seeds 5-9 (after apply_heldout_patch.py).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"; mkdir -p logs
PY=${PY:-python3}
export PYTORCH_ENABLE_MPS_FALLBACK=0 PYTHONHASHSEED=0
S2=phase2/stream2_spectral_operator; S3=phase2/stream3_morpho_plasticity; S4=phase2/stream4_recursive_topo
run(){ local n=$(basename "$1" .py); local t=$SECONDS; "$PY" "$1" > "logs/$n.log" 2>&1; echo "$n exit=$? $((SECONDS-t))s" >> logs/STATUS; }
( run $S2/round2_cross_pollination/exp_r2_b1_period_p_rope.py ) &
( run $S4/round2_cross_pollination/run_hybrid1_h4_nyquist.py; run $S4/round2_cross_pollination/run_hybrid1b_decoupled_nyquist.py; run $S4/round2_cross_pollination/run_hybrid1c_curriculum_cure.py ) &
( run $S2/run_hspec2_gsf.py; run $S2/run_hspec3_invariants.py; run $S4/round2_cross_pollination/run_hybrid3_stasheff_s4_s5.py; run $S2/round2_cross_pollination/exp_r2_b2_2unitary_pc.py ) &
( run $S3/round2_cross_pollination/run_r2_hybrid_c.py; run $S3/exp_hmorph1_width_rg.py; run $S3/exp_hmorph2_plasticity.py; run $S4/exp1_operad_ca.py; run $S4/exp3_meyer_quasicrystal.py; run $S4/exp4_targeted_stress_and_discoveries.py; run $S4/round2_cross_pollination/run_hybrid2_2unitary_sheaf.py ) &
wait; echo ALL_DONE >> logs/STATUS
