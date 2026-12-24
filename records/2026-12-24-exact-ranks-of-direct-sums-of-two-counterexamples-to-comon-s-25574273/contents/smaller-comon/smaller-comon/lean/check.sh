#!/bin/sh
# Run inside the environment of mathlib at the revision specified in README.md.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for module in Equations Grids Obstruction Plane Challenge
do
  lean -j 3 -o "$out/$module.olean" "$module.lean"
done
