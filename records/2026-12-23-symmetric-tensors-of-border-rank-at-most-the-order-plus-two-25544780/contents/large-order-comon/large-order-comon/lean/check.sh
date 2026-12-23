#!/bin/sh
# Requires Lean and the Mathlib environment specified in the archive README.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for module in Profile Transfer Powers Challenge
do
  lean -j 3 -o "$out/$module.olean" "$module.lean"
done
