#!/usr/bin/env bash
# Rebuild paper/ququint-schmidt-attainment.pdf from its Markdown source (Pandoc 3.14 and Tectonic).
# Run from anywhere; the archive root is the parent of this folder.
set -euo pipefail
cd "$(dirname "$0")/.."
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1798502400}"
NAME=ququint-schmidt-attainment
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/paper/figures"
cp paper/figures/ordering.pdf "$out/paper/figures/"
pandoc "paper/$NAME.md" --from=markdown+raw_tex+tex_math_dollars+tex_math_single_backslash \
    --to=latex --wrap=none --syntax-highlighting=none --standalone \
    --template=paper/template.tex -o "$out/$NAME.tex"
# Pre-2025 graphicx has no alt key. The visible caption carries the same text.
sed -E -i.bak 's/,alt=\{[^{}]*\}\]/]/g' "$out/$NAME.tex"
(cd "$out" && tectonic --keep-logs --chatter=minimal "$NAME.tex")
cp "$out/$NAME.pdf" "paper/$NAME.pdf"
if grep -E 'Overfull|Missing character|LaTeX Warning|undefined' "$out/$NAME.log"; then exit 1; fi
