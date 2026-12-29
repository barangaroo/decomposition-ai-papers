#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p output/pdf
pandoc PROOF.md --from=markdown+raw_tex+tex_math_dollars+tex_math_single_backslash \
    --to=latex --wrap=none --syntax-highlighting=none --standalone \
    --template=paper/draft.tex -o "$out/Schmidt-differences.tex"
(cd "$out" && tectonic --keep-logs --chatter=minimal Schmidt-differences.tex)
cp "$out/Schmidt-differences.pdf" output/pdf/
grep -E 'Overfull|Missing character|LaTeX Warning' "$out/Schmidt-differences.log" || true
