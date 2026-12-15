#!/usr/bin/env bash
# Rebuild the bridge and print the axioms of its five theorems.
# Needs elan. A fresh checkout fetches Mathlib 0df444a (lake exe cache get) on first run.
set -euo pipefail
cd "$(dirname "$0")"

echo "== upstream files (must match the hashes in README.md)"
shasum -a 256 Upstream/AnthropicStatement.lean Upstream/OpenAIVPVNP.lean

if [ ! -d .lake/packages/mathlib ]; then
  lake update
  lake exe cache get
fi

echo "== build"
lake build

echo "== axioms"
lake env lean Axioms.lean

echo "== no sorry / native_decide / new axioms in the bridge"
if grep -nE 'sorry|native_decide|^axiom|implemented_by' VPVNPBridge/*.lean; then
  echo "FAIL"; exit 1
fi
echo "PASS"
