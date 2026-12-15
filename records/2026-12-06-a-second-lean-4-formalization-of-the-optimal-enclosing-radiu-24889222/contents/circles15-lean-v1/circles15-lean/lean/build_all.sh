#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
CAMP="$(cd "$DIR/.." && pwd)"
ROOT="$(cd "$DIR/../../../.." && pwd)"
FC="${FC_ROOT:-$ROOT/01_LITERATURE/ai-lab-proofs/lab-repos/google-deepmind/formal-conjectures}"
export FC_ROOT="$FC"

export PATH="$HOME/.elan/bin:$PATH"
export LEAN_PATH="$DIR/build:$FC/.lake/build/lib/lean:$FC/.lake/packages/mathlib/.lake/build/lib/lean:$FC/.lake/packages/batteries/.lake/build/lib/lean:$FC/.lake/packages/Qq/.lake/build/lib/lean:$FC/.lake/packages/aesop/.lake/build/lib/lean:$FC/.lake/packages/proofwidgets/.lake/build/lib/lean:$FC/.lake/packages/importGraph/.lake/build/lib/lean:$FC/.lake/packages/LeanSearchClient/.lake/build/lib/lean:$FC/.lake/packages/plausible/.lake/build/lib/lean"

if [ "${1:-}" = "--clean" ]; then
  echo "[clean] Removing $DIR/build"
  rm -rf "$DIR/build"
fi

echo "[1/6] Static hygiene check on Circles15/*.lean (comments stripped) ..."
python3 - "$DIR/Circles15" <<'PY'
import pathlib, re, sys

def strip_comments(s: str) -> str:
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s[i:i+2] == "--":
            j = s.find("\n", i)
            if j == -1: break
            out.append("\n"); i = j + 1
        elif s[i:i+2] == "/-":
            depth += 1; i += 2
        elif depth > 0 and s[i:i+2] == "-/":
            depth -= 1; i += 2
        elif depth == 0:
            out.append(s[i]); i += 1
        else:
            i += 1
    assert depth == 0, "Unclosed comment"
    return "".join(out)

banned = re.compile(r"\b(sorry|admit|native_decide|axiom|implemented_by|extern|unsafe)\b")
root = pathlib.Path(sys.argv[1])
files = sorted(root.glob("*.lean"))
assert len(files) >= 24, f"Expected >=24 .lean files, found {len(files)}"
for p in files:
    code = strip_comments(p.read_text(encoding="utf-8"))
    hits = banned.findall(code)
    assert not hits, f"FAIL: forbidden tokens {hits} in {p}"
print(f"  OK: {len(files)} Lean files scanned, 0 forbidden tokens.")
PY

echo "[2/6] Literal statement match vs FormalConjectures/Wikipedia/SquarePacking.lean ..."
python3 "$CAMP/verify/check_fc_match.py"

echo "[3/6] Compiling core mathematical modules ..."
for mod in Defs AcosBounds UpperBound Reduction LocalAnalytic TreeChecker Compositions; do
  echo "  -> Circles15/$mod"
  "$DIR/run_lean.sh" "Circles15/$mod"
done

echo "[4/6] Compiling 16 certificate shards (CertShard00..15) in parallel ..."
seq -w 0 15 | xargs -P 16 -I {} sh -c '"$1/run_lean.sh" "Circles15/CertShard$2" && echo "  -> OK CertShard$2"' _ "$DIR" "{}"

echo "[5/6] Compiling AllComps and Main ..."
"$DIR/run_lean.sh" "Circles15/AllComps"
"$DIR/run_lean.sh" "Circles15/Main"

echo "[6/6] Auditing axioms and literal statement match (VerifyAxioms.lean) ..."
AX_OUT="$(elan run v4.33.1 lean -R "$DIR" "$DIR/VerifyAxioms.lean" 2>&1)"
echo "$AX_OUT"

python3 - "$AX_OUT" <<'PY'
import re, sys
txt = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected_thms = {
    "SquarePacking.fifteen_circle_packing_in_circle_bound",
    "SquarePacking.least_fifteen_circle_packing_in_circle",
}
found = {}
for m in re.finditer(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", txt, re.M):
    thm = m.group(1)
    axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
    found[thm] = axs
    extra = axs - allowed
    assert not extra, f"FAIL: {thm} uses disallowed axioms: {extra}"
assert expected_thms.issubset(found.keys()), f"FAIL: missing axioms for {expected_thms - set(found.keys())}"
print("PASS: Both theorems verified using ONLY standard Lean axioms:", sorted(allowed))
PY
