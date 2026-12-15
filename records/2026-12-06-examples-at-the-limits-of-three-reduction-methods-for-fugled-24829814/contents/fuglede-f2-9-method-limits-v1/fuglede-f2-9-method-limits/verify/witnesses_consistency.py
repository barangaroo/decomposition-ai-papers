#!/usr/bin/env python3
"""Check that every explicit witness in data/witnesses.json is the set that the
verifiers actually test.

The two verifiers (verify_all.py, independent_check.py) carry their witnesses
inline. This script parses both sources with the standard-library `ast` module
(it does not import or run them), collects every literal list/tuple/set of
integers (including nested ones) and every integer constant, and asserts that
each witness in data/witnesses.json occurs as a literal in
independent_check.py and (except the 6-clique, which verify_all.py finds by
search) in verify_all.py.
A witness list is compared as a set, except f7_a_sequence and lambda_labels,
which are compared as ordered sequences. Standard library only. Refuses to run
under `python -O`.
"""
import ast
import json
import os
import sys

if not __debug__:
    sys.exit("refusing to run under python -O: the checks are assert statements")

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

ORDERED = {"f7_a_sequence", "lambda_labels"}
# verify_all.py finds a maximum clique by branch-and-bound and prints it, so
# the 6-clique is not a literal there; independent_check.py asserts that the
# listed 6-clique lies in the Fourier support.
NOT_LITERAL_IN_AUTHOR = {"six_clique_witness"}


def literals(path):
    tree = ast.parse(open(path, encoding="utf-8").read())
    seqs, sets, ints = set(), set(), set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.List, ast.Tuple, ast.Set)) and node.elts and all(
            isinstance(e, ast.Constant) and type(e.value) is int for e in node.elts
        ):
            vals = tuple(e.value for e in node.elts)
            seqs.add(vals)
            sets.add(frozenset(vals))
        if isinstance(node, ast.Constant) and type(node.value) is int:
            ints.add(node.value)
    return seqs, sets, ints


def present(name, value, lit):
    seqs, sets, ints = lit
    if isinstance(value, int):
        return value in ints
    if name in ORDERED:
        return tuple(value) in seqs
    return frozenset(value) in sets


def main():
    data = json.load(open(os.path.join(ROOT, "data", "witnesses.json"), encoding="utf-8"))
    wit = {}
    for key, block in data.items():
        if isinstance(block, dict):
            wit.update(block)
    for name, value in wit.items():
        if isinstance(value, list):
            assert len(set(value)) == len(value) or name in ORDERED, name + " has repeated entries"
    lit_a = literals(os.path.join(HERE, "verify_all.py"))
    lit_b = literals(os.path.join(HERE, "independent_check.py"))
    missing_a = [n for n, v in wit.items() if not present(n, v, lit_a)]
    found_b = {n for n, v in wit.items() if present(n, v, lit_b)}
    print("witnesses in data/witnesses.json:", len(wit))
    print("not found as literals in verify_all.py:", missing_a)
    print("found as literals in independent_check.py:", sorted(found_b))
    assert set(missing_a) <= NOT_LITERAL_IN_AUTHOR, "witness file disagrees with verify_all.py"
    assert found_b == set(wit), (
        "witness file disagrees with independent_check.py: missing "
        + str(sorted(set(wit) - found_b)))
    print("[OK] data/witnesses.json matches the literals used by both verifiers.")


if __name__ == "__main__":
    sys.exit(main())
