#!/usr/bin/env bash
# reproduce.sh — End-to-end reproduction of the computer-assisted proof of
# X(W) <= 12, I(W) = c(W) <= 24 for 5D bodies of constant width.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

echo "=== [1/5] Building & running pure-integer C99 certifier (NO -lm) ==="
cd "$ROOT/cert"
clang -O3 -Wall -Wextra -Werror certify_cw5_x12.c -o certify_cw5_x12
./certify_cw5_x12

echo ""
echo "=== [2/5] Running zero-float/zero-libm audit & 6 adversarial mutation tests ==="
bash test_mutations.sh

echo ""
echo "=== [3/5] Running independent clean-room Python verifier (Fraction + 40-digit Decimal) ==="
cd "$ROOT/verify"
python3 -B independent_verifier.py

echo ""
echo "=== [4/5] Building & statically auditing Lean 4 (v4.33.1) formalization ==="
cd "$ROOT/lean"
if [ ! -d ".lake/packages/mathlib" ]; then
    lake exe cache get
fi
lake build ConstantWidth5dX12Challenge ConstantWidth5dX12Solution
python3 -B scripts/check_clean.py .

echo ""
echo "=== [5/5] Verifying exact kernel Expr equality, .thmInfo & strict standard axioms ==="
lake env lean --stdin <<'LEAN'
import ConstantWidth5dX12Solution
import Lean.Util.CollectAxioms

#print axioms constant_width_5d_lower_bound_xray
#print axioms constant_width_5d_stage1_geometry
#print axioms constant_width_5d_so5_haar_exists_unique
#print axioms small_cap_kill_general_d
#print axioms spherical_jung_hyperplane_bound_all_d
#print axioms jung_spectral_theorem_all_d
#print axioms eigenvalue_product_lower_bound_all_d
#print axioms block_covariance_det_identity_all_d
#print axioms two_V_CB_5_mono
#print axioms constant_width_5d_x12_main

open Lean in
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `ConstantWidth5dX12Challenge }] {}
  let envS ← importModules #[{ module := `ConstantWidth5dX12Solution }] {}
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let names : List Name := [
    `constant_width_5d_lower_bound_xray,
    `constant_width_5d_stage1_geometry,
    `constant_width_5d_so5_haar_exists_unique,
    `small_cap_kill_general_d,
    `spherical_jung_hyperplane_bound_all_d,
    `jung_spectral_theorem_all_d,
    `eigenvalue_product_lower_bound_all_d,
    `block_covariance_det_identity_all_d,
    `two_V_CB_5_mono,
    `constant_width_5d_x12_main
  ]
  for n in names do
    let some (.thmInfo cC) := envC.find? n
      | throw (IO.userError s!"missing theorem {n} in Challenge (or not .thmInfo)")
    let some (.thmInfo cS) := envS.find? n
      | throw (IO.userError s!"missing theorem {n} in Solution (or not .thmInfo)")
    if cC.levelParams != cS.levelParams || cC.type != cS.type then
      throw (IO.userError s!"MISMATCH on {n}")
    let (axArr, _) ← ((Lean.collectAxioms n : CoreM (Array Name))).toIO
      { fileName := "<audit>", fileMap := default }
      { env := envS }
    for ax in axArr.toList do
      if !allowedAxioms.contains ax then
        throw (IO.userError s!"DISALLOWED AXIOM {ax} used by {n}")
  IO.println "EXACT KERNEL EXPR & AXIOM AUDIT OK: all 10/10 Challenge == Solution .thmInfo declarations verified with standard axioms only."
LEAN

echo ""
echo "ALL 5 VERIFICATION STAGES COMPLETED WITH EXIT CODE 0."
