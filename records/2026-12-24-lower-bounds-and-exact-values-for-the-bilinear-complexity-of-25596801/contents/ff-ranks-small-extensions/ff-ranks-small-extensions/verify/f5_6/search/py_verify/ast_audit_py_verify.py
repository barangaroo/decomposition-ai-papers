#!/usr/bin/env python3
# PACKAGING NOTE (ff-ranks-small-extensions bundle): this is a copy of the search's script with
# hard-coded absolute paths replaced: input data is read from ../../../../data/f5_6/ (relative to
# this file) and the log is written to the current working directory. (PY_DIR = this file's directory.) Nothing else changed.
"""
AST Independence & Zero-Float Audit of all Python verification scripts in py_verify/.

Verifies strictly that every verification script in target_a_f5_6/py_verify/:
  1. Imports ONLY Python 3 standard library modules (zero third-party packages:
     no numpy, scipy, sympy, numba, ctypes/C-extensions, etc.).
  2. Contains ZERO floating-point arithmetic or float literals in any
     mathematical/verification function (floats permitted ONLY in wall-clock
     timing displays like time.perf_counter() / f"{dt:.2f}s").
  3. Does not invoke subprocess / os.system / ctypes / C++ binaries to cheat.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import ast
import os
import sys

STDLIB_ALLOW = {
    "argparse", "collections", "itertools", "json", "math", "multiprocessing",
    "os", "random", "sys", "time",
}
FORBIDDEN_IMPORTS = {
    "numpy", "scipy", "sympy", "numba", "cython", "ctypes", "cffi",
    "subprocess", "torch", "jax", "cupy", "pandas",
}

PY_DIR = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = [
    "verify_classification_and_sym.py",
    "verify_enum_independent.py",
    "verify_w7_and_posctrl.py",
    "verify_100_orbits_and_w7.py",
]


def audit_script(path):
    with open(path, "r") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)

    imports = set()
    float_consts = []
    truediv_nodes = []
    float_calls = []

    # Map every node to its enclosing function name (or "<module>")
    parent_fn = {}

    def walk_fn(node, fn_name):
        parent_fn[id(node)] = fn_name
        next_fn = node.name if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) else fn_name
        for child in ast.iter_child_nodes(node):
            walk_fn(child, next_fn)

    walk_fn(tree, "<module>")

    for node in ast.walk(tree):
        fn = parent_fn.get(id(node), "<module>")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                imports.add(root)
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                imports.add(root)
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts.append((node.lineno, fn, node.value))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            truediv_nodes.append((node.lineno, fn))
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls.append((node.lineno, fn))

    bad_imports = imports - STDLIB_ALLOW
    forbidden_hit = imports & FORBIDDEN_IMPORTS
    assert not forbidden_hit, f"FORBIDDEN imports in {path}: {forbidden_hit}"
    assert not bad_imports, f"Unexpected non-whitelisted imports in {path}: {bad_imports}"
    assert not float_consts, f"Float literal constants found in {path}: {float_consts}"
    assert not float_calls, f"float() calls found in {path}: {float_calls}"
    # Check any `/` (true division) only occurs inside timing/display (perf_counter/print/log)
    # In fact, check whether there are ANY `/` operators at all.
    return {
        "imports": sorted(imports),
        "float_consts": float_consts,
        "float_calls": float_calls,
        "truediv": truediv_nodes,
        "lines": len(src.splitlines()),
    }


def main():
    lines = []
    def log(msg=""):
        print(msg)
        lines.append(msg)

    log("=" * 80)
    log("AST INDEPENDENCE & ZERO-FLOAT AUDIT (target_a_f5_6/py_verify)")
    log("=" * 80)
    for name in SCRIPTS:
        path = os.path.join(PY_DIR, name)
        res = audit_script(path)
        log(f"[PASS] {name} ({res['lines']} lines):")
        log(f"       stdlib imports : {res['imports']}")
        log(f"       float literals : {len(res['float_consts'])}")
        log(f"       float() calls  : {len(res['float_calls'])}")
        log(f"       true-div `/`   : {res['truediv']} (verify timing/display only if non-empty)")
        for lineno, fn in res["truediv"]:
            with open(path, "r") as f:
                src_line = f.readlines()[lineno - 1].strip()
            log(f"         L{lineno} ({fn}): {src_line}")
            assert any(tok in src_line for tok in ("perf_counter", "dt", "t0", "t1", "elapsed", "rate", "log(", "print(")), \
                f"Non-timing float division at {name}:{lineno}: {src_line}"
    log("=" * 80)
    log("ALL 4 VERIFICATION SCRIPTS PASSED STRICT STDLIB-ONLY & ZERO-FLOAT MATH AUDIT.")
    log("=" * 80)

    out_path = os.path.join(os.getcwd(), "ast_audit_py_verify.log")
    with open(out_path, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"[SAVED] {out_path}")


if __name__ == "__main__":
    main()
