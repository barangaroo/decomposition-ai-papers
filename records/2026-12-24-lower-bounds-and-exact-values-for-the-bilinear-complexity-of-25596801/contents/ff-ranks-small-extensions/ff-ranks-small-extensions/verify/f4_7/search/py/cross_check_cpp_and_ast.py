#!/usr/bin/env python3
# [package copy] Edited for the publication bundle (otherwise identical to the search original):
#   input data are read from $F47_DATA (default ../../data/f4_7/search) and outputs written to $F47_OUT
#   (default build), both relative to verify/f4_7; worker counts come from env JOBS (default 4).
"""
Cross-check script verifying:
  1. 100% bit-for-bit equality of S_7, S_8, S_6d sets between independent Python
     classification (py_verify/classified_15_7_7.json) and the search's cpp/classes_15_7_7.txt.
  2. 100% exact equality of double-coset reps AND full expanded S_15 MI sets (252 + 7,920)
     between py_verify/mi_pairs_15_7_7.json and the search's cpp/mi_pair_orbits_15_7_7.txt.
  3. AST audit of all step1..step4 Python scripts confirming 100% stdlib-only imports and
     zero floating-point arithmetic in mathematical logic (only wall-clock timing formatting).
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import ast
import json
import os
import sys

def _pkg_data(name):
    return os.path.join(os.environ.get("F47_DATA") or os.path.join("..", "..", "data", "f4_7", "search"), name)


def _pkg_out(name):
    d = os.environ.get("F47_OUT") or "build"
    os.makedirs(d, exist_ok=True)
    return os.path.join(d, name)


def _pkg_jobs(default=4):
    try:
        j = int(os.environ.get("JOBS", "0"))
    except ValueError:
        j = 0
    return j if j > 0 else default



STDLIB_ALLOWED = {
    "ast", "collections", "json", "multiprocessing", "os", "sys", "time"
}


def compose(f, g):
    return tuple(f[g[i]] for i in range(15))


def invert_perm(p):
    inv = [0] * 15
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def main():
    py_dir = os.path.dirname(os.path.abspath(__file__))
    cpp_dir = os.path.dirname(_pkg_data("x"))

    # 1. Cross-check S7, S8, S6d against cpp/classes_15_7_7.txt
    with open(_pkg_data("classified_15_7_7.json")) as f:
        py_classes = json.load(f)["classes"]

    cpp_classes = []
    with open(os.path.join(cpp_dir, "classes_15_7_7.txt")) as f:
        for line in f:
            parts = line.strip().split()
            if not parts:
                continue
            if parts[0] == "CLASS":
                cpp_classes.append({"name": parts[1]})
            elif parts[0] in ("S7", "S8", "S6D"):
                cnt = int(parts[1])
                vals = [int(x) for x in parts[2:]]
                assert len(vals) == cnt
                cpp_classes[-1][parts[0]] = vals

    assert len(cpp_classes) == 4
    for ci in range(4):
        assert py_classes[ci]["name"] == cpp_classes[ci]["name"]
        assert sorted(py_classes[ci]["S7"]) == sorted(cpp_classes[ci]["S7"])
        assert sorted(py_classes[ci]["S8"]) == sorted(cpp_classes[ci]["S8"])
        assert sorted(py_classes[ci]["S6d"]) == sorted(cpp_classes[ci]["S6D"])
    print("[PASS] 100% exact bit-for-bit match on S_7, S_8, S_6d across all 4 classes M_0..M_3 vs cpp/classes_15_7_7.txt.")

    # 2. Cross-check MI pair orbits against cpp/mi_pair_orbits_15_7_7.txt
    with open(_pkg_data("mi_pairs_15_7_7.json")) as f:
        py_mi = json.load(f)["pairs"]

    cpp_mi = {}
    with open(os.path.join(cpp_dir, "mi_pair_orbits_15_7_7.txt")) as f:
        lines = [l.strip() for l in f if l.strip()]
    idx = 0
    while idx < len(lines):
        parts = lines[idx].split()
        assert parts[0] == "PAIR"
        ia, ib, cnt, tot = int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])
        idx += 1
        reps = []
        for _ in range(cnt):
            reps.append(tuple(int(x) for x in lines[idx].split()))
            idx += 1
        cpp_mi[(ia, ib)] = (tot, reps)

    assert len(cpp_mi) == 10
    for (ia, ib), (cpp_tot, cpp_reps) in cpp_mi.items():
        key = f"{ia},{ib}"
        assert key in py_mi, f"Missing pair key {key}"
        py_entry = py_mi[key]
        assert py_entry["total_mi_perms_in_S15"] == cpp_tot
        py_reps = [tuple(r) for r in py_entry["double_coset_reps"]]
        assert py_reps == sorted(cpp_reps), f"Canonical reps mismatch on ({ia},{ib})."
        if py_reps:
            aut = [tuple(g) for g in py_classes[ia]["aut_semi"]]
            exp_py = set()
            exp_cpp = set()
            for r in py_reps:
                for g in aut:
                    for h in aut:
                        exp_py.add(compose(g, compose(r, h)))
                        exp_py.add(compose(g, compose(invert_perm(r), h)))
            for r in cpp_reps:
                for g in aut:
                    for h in aut:
                        exp_cpp.add(compose(g, compose(r, h)))
                        exp_cpp.add(compose(g, compose(invert_perm(r), h)))
            assert exp_py == exp_cpp and len(exp_py) == cpp_tot
    print("[PASS] 100% exact match on all 10 unordered pairs (canonical reps + full expanded 252 & 7,920 S_15 MI sets) vs cpp/mi_pair_orbits_15_7_7.txt.")

    # 3. AST audit of all verification scripts
    scripts = [
        "step1_bounds_and_classify.py",
        "step2_verify_mi_pairs.py",
        "step3_verify_3mode_and_trilinear.py",
        "step4_positive_controls.py",
    ]
    for sc in scripts:
        path = os.path.join(py_dir, sc)
        with open(path) as f:
            tree = ast.parse(f.read(), filename=sc)
        imports = set()
        float_nodes = []
        div_nodes = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    imports.add(alias.name.split(".")[0])
            elif isinstance(node, ast.ImportFrom):
                if node.module:
                    imports.add(node.module.split(".")[0])
            elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                float_nodes.append((node.lineno, node.value))
            elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                div_nodes.append(node.lineno)
        assert imports.issubset(STDLIB_ALLOWED), f"Disallowed import in {sc}: {imports - STDLIB_ALLOWED}"
        assert len(float_nodes) == 0, f"Float literal in {sc}: {float_nodes}"
        assert len(div_nodes) == 0, f"Float `/` division in {sc}: {div_nodes}"
        print(f"[PASS] AST audit {sc}: imports={sorted(imports)}, 0 float literals, 0 `/` divisions.")


if __name__ == "__main__":
    main()
