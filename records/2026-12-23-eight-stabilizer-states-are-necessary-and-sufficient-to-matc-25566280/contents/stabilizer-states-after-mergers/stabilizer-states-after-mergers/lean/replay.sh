#!/bin/bash
# Use the bundled Lake project, or a locally cached project at the same pins.
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
cache="$src"
if [[ $# -eq 1 ]]; then cache="$1"; fi
cd "$cache"
cmp lean-toolchain "$src/lean-toolchain"
rev="$(git -C .lake/packages/mathlib rev-parse HEAD)"
test "$rev" = d13f23b723b8a846827a245b89c10fc7d3f11612
printf '# mathlib %s\n' "$rev"
compiler="$(lake env which lean)"
deps="$(lake env printenv LEAN_PATH)"
cd "$src"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$deps"
"$compiler" --version
for name in Cover GroupScore Instance; do
  echo "# lean $name.lean"
  "$compiler" -o "$out/$name.olean" "$name.lean"
done
