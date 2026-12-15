#!/usr/bin/env bash
# Run every check in this package from the package root:  bash verify/run_all.sh
# Writes logs/*.log and logs/run_all_summary.log.
# Steps 1, 2, 4, 5 and 6 need only Python 3.9+ (standard library).
# Step 3 needs the python-sat package (PySAT), e.g. `pip install python-sat`.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
mkdir -p logs
SUMMARY=logs/run_all_summary.log
: > "$SUMMARY"
echo "python: $(python3 --version 2>&1)" | tee -a "$SUMMARY"
echo "platform: $(uname -sm)" | tee -a "$SUMMARY"
python3 -c 'import pysat; print("pysat:", pysat.__version__)' 2>/dev/null | tee -a "$SUMMARY" || echo "pysat: not installed (step 3 will fail)" | tee -a "$SUMMARY"

run() {  # run <label> <logfile> <command...>; set -e stops the script if the command exits nonzero
  local label="$1" log="$2"; shift 2
  local t0 t1
  t0=$(python3 -c 'import time; print(time.time())')
  "$@" > "$log" 2>&1
  t1=$(python3 -c 'import time; print(time.time())')
  python3 -c "import sys; print('%s: exit 0, %.2f s wall' % (sys.argv[1], float(sys.argv[3]) - float(sys.argv[2])))" "$label" "$t0" "$t1" | tee -a "$SUMMARY"
}

run "1 verify_all.py (verifier 1, standard library)" logs/verify_all.log python3 verify/verify_all.py
run "2 AST audit of verify_all.py (no float literals, no /, standard-library imports only)" logs/ast_audit.log python3 - <<'PY'
import ast, pathlib, sys
src = pathlib.Path("verify/verify_all.py").read_text(encoding="utf-8")
tree = ast.parse(src)
allowed_imports = {"fractions", "itertools", "json", "os", "sys"}
banned_names = {"float", "sqrt", "cos", "sin", "pi", "numpy", "scipy", "math"}
for node in ast.walk(tree):
    if isinstance(node, ast.Constant) and isinstance(node.value, float):
        sys.exit(f"ERROR: float constant {node.value} at line {node.lineno}")
    if isinstance(node, ast.Div):
        sys.exit(f"ERROR: float division operator / at line {node.lineno}")
    if isinstance(node, ast.Name) and node.id in banned_names:
        sys.exit(f"ERROR: banned identifier {node.id} at line {node.lineno}")
    if isinstance(node, ast.Attribute) and node.attr in banned_names:
        sys.exit(f"ERROR: banned attribute .{node.attr} at line {node.lineno}")
    if isinstance(node, ast.Import):
        for alias in node.names:
            if alias.name not in allowed_imports:
                sys.exit(f"ERROR: disallowed import {alias.name} at line {node.lineno}")
    if isinstance(node, ast.ImportFrom) and node.module not in allowed_imports:
        sys.exit(f"ERROR: disallowed import from {node.module} at line {node.lineno}")
print("[OK] AST audit: no float literals, no / operator, no float math names, standard-library imports only in verify/verify_all.py.")
PY
run "3 independent_check.py (verifier 2, PySAT)" logs/independent_check.log python3 verify/independent_check.py
run "4 witnesses_consistency.py (data/witnesses.json vs verifier literals)" logs/witnesses_consistency.log python3 verify/witnesses_consistency.py
run "5 mutation_test.py (6 source mutations, each must exit nonzero)" logs/mutation_test.log python3 verify/mutation_test.py
run "6 refusal under python -O (each program must exit nonzero)" logs/optimize_refusal.log bash -c '
for p in verify/verify_all.py verify/independent_check.py verify/witnesses_consistency.py verify/mutation_test.py; do
  if python3 -O "$p" >/dev/null 2>&1; then echo "ERROR: $p ran under -O"; exit 1; fi
  echo "$p refused to run under python -O"
done
echo "[OK] all four programs refuse to run under python -O."'
for f in logs/verify_all.log logs/ast_audit.log logs/independent_check.log logs/witnesses_consistency.log logs/mutation_test.log logs/optimize_refusal.log; do
  echo "--- last line of $f: $(tail -1 "$f")" | tee -a "$SUMMARY"
done
echo "ALL SIX STEPS EXITED 0" | tee -a "$SUMMARY"
