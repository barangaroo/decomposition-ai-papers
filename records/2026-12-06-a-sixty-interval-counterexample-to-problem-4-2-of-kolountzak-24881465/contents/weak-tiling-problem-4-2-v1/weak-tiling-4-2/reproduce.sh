#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

echo "=== 1. Independent exact-rational verification of 60-interval counterexample ==="
python3 - <<'PY'
from fractions import Fraction
import math

A1 = sorted({(225*a + 100*b + 180*c) % 900 for a in range(2) for b in range(3) for c in range(5)})
A2 = sorted({(450*a + 300*b + 576*c) % 900 for a in range(2) for b in range(3) for c in range(5)})
A = sorted([2*x for x in A1] + [2*y + 1801 for y in A2])
A0 = sorted([2*x for x in A1] + [2*y + 1 for y in A2])
assert len(A1) == 30 and len(A2) == 30 and len(A) == 60 and len(A0) == 60
assert min(A[i+1] - A[i] for i in range(59)) == 40
assert max(A) == 3553 and max(A0) == 1753

def vp(x, p): return 2 if x % (p*p) == 0 else (1 if x % p == 0 else 0)
wt = {
    (0,0,0): Fraction(1,24), (1,0,0): Fraction(1,24), (2,0,0): Fraction(1,24),
    (0,1,0): Fraction(1,30), (0,2,0): Fraction(1,30),
    (0,1,1): Fraction(1,20), (0,1,2): Fraction(1,20),
    (1,1,1): Fraction(3,16), (2,1,1): Fraction(3,16),
    (1,2,1): Fraction(1,4), (2,2,2): Fraction(1,1),
}
def w(m): return wt.get((vp(m % 900, 2), vp(m % 900, 3), vp(m % 900, 5)), Fraction(0))
assert w(0) == 1
for q in range(900):
    assert sum(w(q - a) for a in A1) == 1
    assert sum(w(q - a) for a in A2) == 1
W = [w(m // 2) if m % 2 == 0 else Fraction(0) for m in range(1800)]
for x in range(1800):
    assert sum(W[(x - a) % 1800] for a in A0) == 1
print("[OK] Exact rational checks passed (all 900 Z_900 and 1800 Z_1800 convolutions).")
PY

echo "=== 2. Building Lean 4 Challenge and Solution ==="
cd "$ROOT/lean"
lake build Challenge Solution

echo "=== 3. Static cleanliness audit (zero sorry/admit/axiom/native_decide/set_option/metaprog) ==="
python3 scripts/check_clean.py .
python3 scripts/check_clean.py Solution.lean

echo "=== 4. Kernel Expr-equality & standard-axioms-only audit ==="
python3 scripts/verify_kernel.py

echo "=== 5. Checksum verification ==="
if [ -f SHA256SUMS ]; then
  shasum -a 256 -c SHA256SUMS
fi

echo "=== ALL REPRODUCE CHECKS PASSED ==="
