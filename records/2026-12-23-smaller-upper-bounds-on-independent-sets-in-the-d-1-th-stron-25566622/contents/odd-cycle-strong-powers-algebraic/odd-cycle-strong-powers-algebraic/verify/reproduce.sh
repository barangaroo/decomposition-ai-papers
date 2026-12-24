#!/usr/bin/env bash
# Static scan of algebra_exact.py (no floating-point literals, no float/trigonometric names,
# standard-library imports only), then run it. Do not pass -O to Python.
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
VERIFIER="$SCRIPT_DIR/algebra_exact.py"
echo "=== Static scan of verify/algebra_exact.py ==="
python3 -B - "$VERIFIER" <<'PY'
import ast, sys
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
path = sys.argv[1]
src = open(path, "r", encoding="utf-8").read()
tree = ast.parse(src, filename=path)
allowed_imports = {"fractions", "itertools", "math", "sys"}
forbidden = {"float", "cos", "sin", "tan", "pi", "sqrt", "log", "exp", "floor", "ceil"}
for node in ast.walk(tree):
    if isinstance(node, ast.Import):
        for alias in node.names:
            assert alias.name in allowed_imports, f"Disallowed import: {alias.name}"
    elif isinstance(node, ast.ImportFrom):
        assert node.module in allowed_imports, f"Disallowed import from: {node.module}"
    elif isinstance(node, ast.Constant) and isinstance(node.value, float):
        raise AssertionError(f"Float literal found at line {node.lineno}: {node.value}")
    elif isinstance(node, ast.Name) and node.id in forbidden:
        raise AssertionError(f"Forbidden float symbol '{node.id}' at line {node.lineno}")
    elif isinstance(node, ast.Attribute) and node.attr in forbidden:
        raise AssertionError(f"Forbidden float attribute '.{node.attr}' at line {node.lineno}")
print("Static scan: no float literals, no float/trig names, imports limited to fractions, itertools, math, sys.")
PY
echo "=== Running verify/algebra_exact.py ==="
python3 -B "$VERIFIER"
