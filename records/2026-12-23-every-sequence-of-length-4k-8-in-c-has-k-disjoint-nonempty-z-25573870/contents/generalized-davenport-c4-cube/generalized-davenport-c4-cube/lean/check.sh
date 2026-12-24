#!/bin/sh
# Compile the Lean development with Lean 4.36.0 in a fresh temporary directory, type-check the
# statements in Audit.lean against the proofs, and print the axioms of every main declaration.
# Needs elan (https://github.com/leanprover/elan) or a Lean 4.36.0 binary in LEAN.
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
PATH="$HOME/.elan/bin:$PATH"
if [ -n "${LEAN:-}" ]; then RUN="$LEAN"; else RUN="elan run leanprover/lean4:v4.36.0 lean"; fi
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
cp "$HERE/DavenportC4CubeSolution.lean" "$HERE/Audit.lean" "$TMP/"
cd "$TMP"
$RUN --version | sed 's/,.*//'
$RUN -o DavenportC4CubeSolution.olean DavenportC4CubeSolution.lean
LEAN_PATH="$TMP" $RUN Audit.lean > audit.out
cat audit.out
n=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" audit.out || true)
bad=$(grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]" audit.out | grep -c . || true)
[ "$n" -eq 8 ] && [ "$bad" -eq 0 ] || { echo "axiom check failed"; exit 1; }
echo "Lean check finished: 8 declarations, standard axioms only."
