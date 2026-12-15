#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
: "${FC_ROOT:?set FC_ROOT to a built google-deepmind/formal-conjectures checkout}"
FC="$FC_ROOT"
LP="$ROOT/build:$FC/.lake/build/lib/lean"
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  LP="$LP:$p"
done
export LEAN_PATH="$LP"
export PATH="$HOME/.elan/bin:$PATH"

MOD="$1" # e.g. Circles15/Defs
mkdir -p "$(dirname "$ROOT/build/$MOD.olean")"
exec elan run v4.33.1 lean -R "$ROOT" -o "$ROOT/build/$MOD.olean" "$ROOT/$MOD.lean"
