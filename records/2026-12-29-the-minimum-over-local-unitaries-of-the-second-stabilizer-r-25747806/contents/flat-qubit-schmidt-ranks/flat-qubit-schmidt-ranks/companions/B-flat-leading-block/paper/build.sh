#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p output/pdf
pandoc PROOF.md --from=markdown+raw_tex+tex_math_dollars+tex_math_single_backslash \
    --to=latex --wrap=none --syntax-highlighting=none --standalone \
    --template=paper/draft.tex -o "$out/Schmidt-tails.tex"
(cd "$out" && tectonic --keep-logs --chatter=minimal Schmidt-tails.tex)
cp "$out/Schmidt-tails.pdf" output/pdf/
grep -E 'Overfull|Missing character|LaTeX Warning' "$out/Schmidt-tails.log" || true
