#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

echo "================================================================="
echo "  F_13^3 FUGLEDE & APOLARITY MASTER 4-LAYER VERIFICATION SUITE"
echo "================================================================="

echo ""
echo "[LAYER 0] Zero-float AST audit on Python generator and V1 verifier + C++ source check..."
python3 - <<'PY'
import ast, re
for fname in ("generate_certs.py", "verifier_v1_py.py"):
    with open(fname) as f:
        src = f.read()
    tree = ast.parse(src, filename=fname)
    banned_names = {"float", "sqrt", "cos", "sin", "pi", "numpy", "scipy", "math"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value} in {fname}:{node.lineno}")
        if isinstance(node, ast.Name) and node.id in banned_names:
            raise AssertionError(f"Banned float/math identifier {node.id} in {fname}:{node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr in banned_names:
            raise AssertionError(f"Banned float/math attribute {node.attr} in {fname}:{node.lineno}")
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name in banned_names:
                    raise AssertionError(f"Banned import {al.name} in {fname}:{node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module in banned_names:
            raise AssertionError(f"Banned from-import {node.module} in {fname}:{node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True-division '/' found in {fname}:{node.lineno} (use '//')")
    print(f"  [OK] {fname}: 0 float literals, 0 '/' divisions, 0 float/math imports")

with open("verifier_v2_cpp.cpp") as f:
    csrc = f.read()
for tok in ("double", "float", "cmath", "sqrt"):
    if re.search(rf"\b{tok}\b", csrc):
        raise AssertionError(f"Banned float token '{tok}' in verifier_v2_cpp.cpp")
print("  [OK] verifier_v2_cpp.cpp: 0 float/double/cmath/sqrt tokens")
PY

echo ""
echo "[LAYER 1] Regenerating exact certificates and running V1 Python verifier (+ 14 tampers)..."
python3 generate_certs.py
python3 verifier_v1_py.py

echo ""
echo "[LAYER 2] Compiling and running V2 standalone C++17 (-O3 -Wall -Wextra -Werror) verifier (+ 10 tampers)..."
c++ -std=c++17 -O3 -Wall -Wextra -Werror verifier_v2_cpp.cpp -o verifier_v2_cpp
./verifier_v2_cpp

echo ""
echo "[LAYER 3] Building Core-Lean 4 formalization and auditing transitive axioms..."
(
  cd lean
  lake build
  lake env lean --run audit_axioms.lean
)

echo ""
echo "================================================================="
echo "  ALL 4 VERIFICATION LAYERS PASSED CLEANLY!"
echo "================================================================="
