#!/usr/bin/env bash
# Reproduction script for granville-squarefree-abc-lean4.
# Usage:
#   bash reproduce.sh              # checksums + Python verify/stress/-O + Lean build/leanchecker/AxiomCheck
#   bash reproduce.sh --python     # checksums + Python verify/stress/-O only
#   bash reproduce.sh --lean       # checksums + Lean build/leanchecker/AxiomCheck only
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
MODE="${1:---all}"
PY="${PYTHON:-python3}"

echo "=== 1. Checksums ==="
( cd "$ROOT" && shasum -a 256 -c SHA256SUMS )

if [ "$MODE" = "--all" ] || [ "$MODE" = "--python" ]; then
  echo "=== 2. Python exact verifier (verify/verify.py) ==="
  ( cd "$ROOT/verify" && "$PY" -B -I verify.py )
  echo "=== 3. Python stress & mutation suite (verify/stress.py) ==="
  ( cd "$ROOT/verify" && "$PY" -B -I stress.py )
  echo "=== 4. Confirm -O refusal on verify.py and stress.py ==="
  for f in verify.py stress.py; do
    if ( cd "$ROOT/verify" && "$PY" -B -I -O "$f" >/dev/null 2>&1 ); then
      echo "ERROR: $f did not refuse -O"
      exit 1
    fi
  done
  echo "[VERIFIED] Both verify.py and stress.py refused -O"
fi

if [ "$MODE" = "--all" ] || [ "$MODE" = "--lean" ]; then
  echo "=== 5. Lean 4 build, leanchecker, and AxiomCheck ==="
  (
    cd "$ROOT/lean"
    lake build
    lake env leanchecker GranvilleSquarefree
    lake env lean AxiomCheck.lean
  )
fi

echo "REPRODUCTION COMPLETE"
