#!/bin/sh
# Static scan of the proof files of this record (not the statement files, which contain
# `sorry` by design, nor the audit files, which use `sorry`/`#eval` by design).
# Files scanned: LassakSolution.lean, CubeCover.lean, Solution/Lassak/*.lean.
# Run from the lean/ directory:  sh scripts/check_clean_proof_files.sh
# The exit code is that of check_clean.py (0 = clean); the temporary copy is always removed.
tmp=$(mktemp -d) || exit 1
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/Solution" &&
cp LassakSolution.lean CubeCover.lean "$tmp/" &&
cp -R Solution/Lassak "$tmp/Solution/" || exit 1
python3 scripts/check_clean.py "$tmp"
