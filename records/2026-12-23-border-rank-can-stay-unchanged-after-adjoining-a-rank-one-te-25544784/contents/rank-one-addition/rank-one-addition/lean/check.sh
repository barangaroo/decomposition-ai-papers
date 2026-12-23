#!/bin/sh
# Use lake env in the pinned mathlib checkout. No project build files are written.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for module in Limits Moving Border Example Characters Upper Rigidity Separation Dual \
    Multipliers Adjust Obstruction Statement Result Rectangular Partner Flattening \
    LimitLaw Conclusions Literal Challenge
do
  lean -j 3 -o "$out/$module.olean" "$module.lean"
done
if [ "${CHECK_FRESH:-0}" = 1 ]; then
  LEAN_NUM_THREADS=3 leanchecker --fresh -v Challenge >&2
fi
