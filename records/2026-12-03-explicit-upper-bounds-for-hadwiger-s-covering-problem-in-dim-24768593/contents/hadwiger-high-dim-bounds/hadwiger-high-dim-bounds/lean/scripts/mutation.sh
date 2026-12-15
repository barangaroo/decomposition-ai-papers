#!/usr/bin/env bash
# Mutation test for the natural-number certifiers (Solution/Certify.lean). Run from lean/ after the build.
# The d = 5 certificate (Theorem 3') must be accepted with B = 614 and rejected with B = 613;
# the n = 9 certificate (Theorem 2') must be accepted with B = 15762 and rejected with B = 15760
# (the next smaller even value). Each equation is checked by the kernel with `rfl`; if any is
# wrong, Lean reports an error and the script exits non-zero before printing the final line.
set -euo pipefail
cd "$(dirname "$0")/.."
lake env lean --stdin <<'EOF'
import Solution.Certify
open HadwigerHighDim.Certify
example : thm3CertCheck 5 5452 100000 572 614 = true := rfl
example : thm3CertCheck 5 5452 100000 572 613 = false := rfl
example : thm2CertCheck 9 4396 195729 100000 7513 100 15762 = true := rfl
example : thm2CertCheck 9 4396 195729 100000 7513 100 15760 = false := rfl
EOF
echo "MUTATION TEST OK: B = 614 and 15762 accepted, B = 613 and 15760 rejected"
