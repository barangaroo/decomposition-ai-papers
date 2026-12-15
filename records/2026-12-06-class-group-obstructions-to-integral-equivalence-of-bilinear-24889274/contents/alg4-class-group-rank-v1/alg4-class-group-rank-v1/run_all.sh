#!/usr/bin/env bash
# Reruns every verifier in this archive. Needs: python3 (stdlib only), clang++ (C++17), and
# Lean 4 v4.36.0 via elan (`lake` on PATH or in ~/.elan/bin). Set SKIP_LEAN=1 to skip step 4.
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== [1/4] Static zero-float audit ==="
if grep -Eni 'float|double|numpy|scipy|pysat|cmath|isclose|allclose' "$DIR/verify/verifier_v1_py.py" "$DIR/verify/verifier_v2_cpp.cpp" | grep -vE 'ZERO|forbid|FORBIDDEN|comment|#|//'; then
  echo "FAIL: unexpected float/external token in verifiers!"
  exit 1
fi
for J in alg4_certificates.json source_schemes.json; do
  python3 -c 'import json, sys; json.loads(open(sys.argv[1]).read(), parse_float=lambda s: (_ for _ in ()).throw(ValueError(s))); print("[AUDIT] " + sys.argv[2] + ": zero float tokens")' "$DIR/data/$J" "data/$J"
done

echo "=== [2/4] Verifier V1 (Python standard library: int / Fraction) ==="
python3 "$DIR/verify/verifier_v1_py.py" "$DIR/data/alg4_certificates.json"

echo "=== [3/4] Verifier V2 (standalone C++17, own BigInt / BigRat; -Wall -Wextra -Werror) ==="
clang++ -std=c++17 -O2 -Wall -Wextra -Werror "$DIR/verify/verifier_v2_cpp.cpp" -o "$TMP/v2_alg4"
"$TMP/v2_alg4" "$DIR/data/alg4_certificates.json"

if [ "${SKIP_LEAN:-0}" = "1" ]; then
  echo "=== [4/4] Lean 4 build and axiom audit: SKIPPED (SKIP_LEAN=1) ==="
else
  echo "=== [4/4] Core-Lean 4 build and transitive axiom audit ==="
  export PATH="$HOME/.elan/bin:$PATH"
  lake --dir "$DIR/lean" build
  (cd "$DIR/lean" && lake env lean --run audit_axioms.lean)
fi

echo "=== all verification steps in run_all.sh completed with exit status 0 ==="
