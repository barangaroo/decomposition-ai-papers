#!/usr/bin/env bash
# Run with a Lean 4.34.1 toolchain and the pinned upstream imports on LEAN_PATH.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src"/{SixLocal,SixHeight,Lengths,Reduction}.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp:${LEAN_PATH:?Provide absolute paths to the upstream build and its dependencies}"
lean --version | rg -q 'version 4\.34\.1'
if rg -nw 'sorry|axiom|admit|native_decide' -g '*.lean' .; then exit 1; fi
for mod in SixLocal SixHeight Lengths Reduction; do
    lean -j1 -DautoImplicit=false -o "$mod.olean" "$mod.lean"
done | tee axioms.log
diff -u "$src/../logs/axioms.log" axioms.log
if [[ ${FRESH:-0} == 1 ]]; then leanchecker -v --fresh Reduction; fi
