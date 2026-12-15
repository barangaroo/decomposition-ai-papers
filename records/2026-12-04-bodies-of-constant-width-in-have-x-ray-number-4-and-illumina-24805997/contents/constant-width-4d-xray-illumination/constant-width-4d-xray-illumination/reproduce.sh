#!/usr/bin/env bash
# reproduce.sh — End-to-end reproduction of the computer-assisted proof of
# X(W) = 4, I(W) <= 8, c(W) <= 8 for 4D bodies of constant width.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

echo "=== [1/4] Building & running pure-integer C99 certifiers (NO -lm) ==="
cd "$ROOT/cert"
clang -O3 -Wall -Wextra -Werror certify_thin.c -o certify_thin
clang -O3 -Wall -Wextra -Werror -pthread certify_sep2.c -o certify_sep2
clang -O3 -Wall -Wextra -Werror -pthread certify_slab.c -o certify_slab

./certify_thin
./certify_sep2
./certify_slab

echo ""
echo "=== [2/4] Running zero-float/zero-libm symbol audit & 4 mutation tests ==="
bash test_mutations.sh

echo ""
echo "=== [3/4] Building & checking Lean 4 (v4.33.1) formalization ==="
cd "$ROOT/lean"
lake exe cache get
lake build ConstantWidth4dX4Challenge ConstantWidth4dX4Solution
python3 scripts/check_clean.py .

echo ""
echo "=== [4/4] Verifying exact kernel Expr equality & #print axioms ==="
lake env lean --stdin <<'LEAN'
import ConstantWidth4dX4Solution

#print axioms constant_width_4d_lower_bound_xray
#print axioms constant_width_4d_stage1_geometry
#print axioms constant_width_4d_so4_haar_exists_unique
#print axioms constant_width_4d_zero_volume_trace_bound
#print axioms constant_width_4d_jung_spectral_theorem
#print axioms constant_width_4d_small_cap_kill
#print axioms constant_width_4d_conic_slab_kill
#print axioms constant_width_4d_two_contact_predicate
#print axioms constant_width_4d_contact_predicate_general
#print axioms constant_width_4d_contact_convex_combination
#print axioms constant_width_4d_flyspeck_main

open Lean in
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `ConstantWidth4dX4Challenge }] {}
  let envS ← importModules #[{ module := `ConstantWidth4dX4Solution }] {}
  let names : List Name := [
    `constant_width_4d_lower_bound_xray,
    `constant_width_4d_stage1_geometry,
    `constant_width_4d_so4_haar_exists_unique,
    `constant_width_4d_zero_volume_trace_bound,
    `constant_width_4d_jung_spectral_theorem,
    `constant_width_4d_small_cap_kill,
    `constant_width_4d_conic_slab_kill,
    `constant_width_4d_two_contact_predicate,
    `constant_width_4d_contact_predicate_general,
    `constant_width_4d_contact_convex_combination,
    `constant_width_4d_flyspeck_main
  ]
  for n in names do
    let some cC := envC.find? n | throw (IO.userError s!"missing {n} in Challenge")
    let some cS := envS.find? n | throw (IO.userError s!"missing {n} in Solution")
    if cC.levelParams != cS.levelParams || cC.type != cS.type then
      throw (IO.userError s!"MISMATCH on {n}")
  IO.println "EXACT KERNEL EXPR MATCH: all 11 Challenge == Solution declarations verified."
LEAN

echo ""
echo "ALL CHECKS COMPLETED WITH EXIT CODE 0."
