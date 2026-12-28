"""Finite checks on counts, alternative implementations, scaling and negative controls."""

from pathlib import Path
from math import prod
import subprocess
import sys
from contextlib import redirect_stdout
from io import StringIO
import networkx as nx

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

import certify
import fixed

DIR = Path(__file__).resolve().parent
import stress_four as four

PAL = (
    (1,) * 5,
    (1, 1, 1, 1, 11),
    (2, 2, 3, 3, 51),
    (1, 2, 3, 4, 5),
    (1,) * 6,
    (2, 2, 2, 2, 2, 9),
    (2, 3, 5, 7, 11, 109),
    (1, 1, 1, 2, 4, 5, 15),
    (100, 101, 102, 103, 104, 105, 106, 107),
    (1, 2, 3, 4, 5, 6, 7, 8, 9, 100, 150, 10000),
)


def counts():
    ntrees = checks = brute = 0
    for k in range(1, 12):
        for tree in [nx.path_graph(1)] if k == 1 else nx.nonisomorphic_trees(k):
            ntrees += 1
            values = list(four.sizes(tree))
            path = max(dict(tree.degree()).values()) <= 2
            for a in PAL:
                F, Z = four.recurse(tree, a)
                H = sum(
                    a[0] ** h * prod(four.path(a[1:], j) for j in parts)
                    for h, parts in values
                )
                S = four.path(a, k)
                assert Z >= F == H >= S
                assert (Z == S) == (path or a[0] == a[-1])
                checks += 1
                if k <= 5:
                    assert four.full(tree, a) == Z
                    brute += 1
    assert (ntrees, checks, brute) == (436, 4360, 80)
    print("shapes, split sums, exhaustive colouring counts", ntrees, checks, brute)


def rational():
    cases = PAL + (("2/3", "5/6", "17/18", "4/3", "3/2", "16/5", "17/3"),)
    for a in cases:
        passed, steps = certify.check_one(a)
        assert passed, steps
        with redirect_stdout(StringIO()):
            fixed.replay(reversed(a))
        if a == PAL[-1]:
            assert [z[0] for z in steps] == list(range(12, 3, -1))
    for a in ([], [0, 1, 2, 3, 4], [-1, 2, 3, 4, 5], [1, 2], [5]):
        for program in (certify.check_one, fixed.replay):
            try:
                with redirect_stdout(StringIO()):
                    program(a)
            except ValueError:
                continue
            raise AssertionError(("bad input accepted", program.__name__, a))
    print(len(cases), "rational checks passed; 5 invalid inputs (including two colours) rejected by both programs")


def controls():
    for name in ("stress_uniform", "fixed", "certify", "direct", "variance"):
        t = subprocess.run(
            [sys.executable, "-B", "-O", str(DIR / (name + ".py"))],
            capture_output=True,
            text=True,
        )
        assert t.returncode and "assertions" in t.stderr.lower(), (name, t.stderr)
    for name, options, err in (
        ("certify", [], "'secant'"),
        ("direct", ["--flint", "5"], "negative term"),
        ("variance", [], "negative coefficient"),
    ):
        t = subprocess.run(
            [sys.executable, "-B", str(DIR / (name + ".py")), "--mutate", *options],
            capture_output=True,
            text=True,
        )
        assert t.returncode and "AssertionError" in t.stderr and err in t.stderr, (
            name,
            t.stderr,
        )
    print("five optimization refusals and three mutations passed")


if __name__ == "__main__":
    rational()
    controls()
    counts()
