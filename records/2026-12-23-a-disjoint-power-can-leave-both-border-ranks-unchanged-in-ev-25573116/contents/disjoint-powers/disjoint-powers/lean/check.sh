#!/bin/sh
# Run inside the built mathlib checkout listed in the README.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for module in Limits Moving Slices Subsets Tensor Products Locus Tangents Lower \
    Border Path Result Challenge
do
  lean -j 3 -o "$out/$module.olean" "$module.lean"
done
if [ "${CHECK_FRESH:-0}" = 1 ]; then
  LEAN_NUM_THREADS=3 leanchecker --fresh -v Challenge >&2
fi
