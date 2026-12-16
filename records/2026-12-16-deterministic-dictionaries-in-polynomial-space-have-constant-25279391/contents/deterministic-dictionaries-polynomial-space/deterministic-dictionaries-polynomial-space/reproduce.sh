#!/usr/bin/env bash
# Reproduce the checks of this archive.
#   bash reproduce.sh            checksums, Python verify + stress + -O refusal, Lean build + axioms + leanchecker
#   bash reproduce.sh --python   checksums and Python only
#   bash reproduce.sh --lean     checksums and Lean only (needs elan; run `lake exe cache get` in lean/ first
#                                to download prebuilt Mathlib, otherwise Mathlib is built from source)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
MODE="${1:---all}"
PY="${PYTHON:-python3}"
echo "=== checksums ==="
( cd "$ROOT" && shasum -a 256 -c SHA256SUMS > /dev/null && echo "all files match SHA256SUMS" )
if [ "$MODE" != "--lean" ]; then
  echo "=== verify/verify.py ==="
  ( cd "$ROOT/verify" && "$PY" -B -I verify.py )
  echo "=== verify/stress.py ==="
  ( cd "$ROOT/verify" && "$PY" -B -I stress.py )
  for f in verify.py stress.py; do
    if ( cd "$ROOT/verify" && "$PY" -B -I -O "$f" > /dev/null 2>&1 ); then echo "ERROR: $f ran under -O"; exit 1; fi
  done
  echo "both scripts refuse to run under python -O"
fi
if [ "$MODE" != "--python" ]; then
  echo "=== Lean ==="
  ( cd "$ROOT/lean" && lake build && lake env lean VerifyAxioms.lean
    for m in Solution.DeltaReplayTheorems Solution.RandomnessBounds Solution.RealisticRandomness \
             Solution.Decoupled.Theorems Solution.Decoupled.FailureProb Solution.Parallel.Theorems Solution.Parallel.FailureProb; do
      lake env leanchecker "$m"; echo "leanchecker $m exit 0"
    done )
fi
echo "REPRODUCTION COMPLETE"
