#!/usr/bin/env bash
# Audit of the built Lean project. Run from lean/ after `lake build`.
# 1. Checks that each of the four theorems has the same kernel type (Expr) in
#    Hadwiger4DChallenge (statements, proofs `sorry`) and Hadwiger4DSolution (proofs),
#    with no universe parameters. Fails with an error if any type differs.
# 2. Prints `#print axioms` for the four theorems and the two certificate lemmas.
# (Kept as a shell script so that scripts/check_clean.py, which forbids `#eval`
#  in .lean files, still scans every .lean file of the project.)
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== Kernel type identity: Challenge vs Solution =="
lake env lean --stdin <<'EOF'
import Lean
open Lean in
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `Hadwiger4DChallenge }] {}
  let envS ← importModules #[{ module := `Hadwiger4DSolution }] {}
  for n in #[`hadwiger_4d_origin_symmetric_covering,
             `hadwiger_4d_centrally_symmetric_covering,
             `hadwiger_4d_opposite_pairs_illumination,
             `quadratic_john_cone_bound_nd] do
    let some c1 := envC.find? n | throw <| IO.userError s!"missing in Challenge: {n}"
    let some c2 := envS.find? n | throw <| IO.userError s!"missing in Solution: {n}"
    if c1.type != c2.type || !c1.levelParams.isEmpty || !c2.levelParams.isEmpty then
      throw <| IO.userError s!"mismatch on {n}"
    IO.println s!"MATCH: {n}"
EOF

echo "== Axioms =="
lake env lean --stdin <<'EOF'
import Hadwiger4DSolution
import Solution.CertData
#print axioms hadwiger_4d_origin_symmetric_covering
#print axioms hadwiger_4d_centrally_symmetric_covering
#print axioms hadwiger_4d_opposite_pairs_illumination
#print axioms quadratic_john_cone_bound_nd
#print axioms Hadwiger4D.BoxCert.cert_lo_valid
#print axioms Hadwiger4D.BoxCert.cert_hi_valid
EOF
