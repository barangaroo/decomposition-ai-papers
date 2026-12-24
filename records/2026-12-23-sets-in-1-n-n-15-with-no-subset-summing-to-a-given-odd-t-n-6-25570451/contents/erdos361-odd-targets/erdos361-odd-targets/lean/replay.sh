#!/bin/bash
# Replay the Lean check (run from the archive root: bash lean/replay.sh).
# Needs a Lake project with the pins of lean/lakefile.toml and lean/lake-manifest.json already built
# (Lean 4.37.0, Mathlib d9b52be35d67acc443d5524b8c8766ce6c777716). Either run, inside lean/,
#   lake exe cache get && lake build
# or point LEAN_PROJECT at another built project with the same pins.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PROJ="${LEAN_PROJECT:-$ROOT/lean}"
total=0
# file : number of declarations whose axioms the file prints at its end
for spec in Erdos361OddN:7 Erdos361E2:5 Erdos361OddHigh:11; do
  name="${spec%%:*}"; want="${spec#*:}"
  F="$ROOT/lean/$name.lean"
  # 1. Source scan: no sorry, admit, native_decide or new axiom outside comments.
  python3 - "$F" <<'PY'
import re, sys
s = re.sub(r"--[^\n]*|/-.*?-/", "", open(sys.argv[1], encoding="utf-8").read(), flags=re.S)
bad = re.findall(r"(?<![\w.])(sorry|admit|native_decide)\b|^\s*axiom\s+\w+", s, re.M)
assert not bad, bad
print("source scan of " + sys.argv[1].rsplit("/", 1)[-1] + ": no sorry, admit, native_decide or axiom")
PY
  # 2. Compile; the file ends with #print axioms for its main declarations.
  OUT="$(cd "$PROJ" && lake env lean "$F")"
  echo "$OUT"
  # 3. Only the three standard axioms, for every printed declaration.
  n=$(echo "$OUT" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]")
  m=$(echo "$OUT" | grep -c "depends on axioms")
  test "$n" -eq "$want" && test "$m" -eq "$want" || { echo "unexpected axioms output in $name"; exit 1; }
  if echo "$OUT" | grep -q "sorryAx\|error"; then echo "error or sorryAx in output of $name"; exit 1; fi
  total=$((total + n))
done
test "$total" -eq 23
echo "Lean replay: 23 declarations in 3 files compiled, axioms propext, Classical.choice, Quot.sound only"
