"""Check grouped recurrences against physical colours and test all boundaries."""

import sys
from itertools import product
from pathlib import Path
import subprocess

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

from groups import Grouped
from paths import walks, tables
from certify import Palette, blocks, valid

HERE = Path(__file__).resolve().parent
import stress_four as trees
import networkx as nx


def cross(s, c):
    # One physical copy per colour, including all copies in the maximal group.
    ordinary = tuple(a for a, m in zip(s, c) for _ in range(m))
    mass = tuple(a * m for a, m in zip(s, c))
    full = Palette((1,) + ordinary)
    reduced = Grouped(s, mass)

    def expand(v):
        return tuple(a for a, m in zip(v, c) for _ in range(m))

    n = 3 * len(s) + 3
    assert reduced.S == walks((1,) + tuple(s), (1,) + mass, len(reduced.S) - 1)
    assert reduced.S == full.S[: len(reduced.S)]
    assert reduced.EO == full.EO[: len(reduced.EO)]
    assert reduced.EO == walks(s, mass, len(reduced.EO))[1:]
    for k in range(n + 1):
        assert expand(reduced.O[k]) == full.O[k]
        assert expand(reduced.V[k]) == full.V[k]
        assert expand(reduced.L[k]) == full.L[k]
    for kind in ("basic", "triple", "pair", "adj"):
        for pair, items in blocks(reduced, kind):
            for label, z in items:
                assert valid(label, z), (s, c, pair, label)
    return (1,) + ordinary


def strict():
    # At unit gaps, zero extra masses and a repeated minimum, every denominator
    # and strict sign survives. Read the entries directly in paths.tables order.
    for q in (2, 3, 4):
        s = list(range(1, q + 1))
        for last in (1, 2):
            w = s.copy()
            w[-1] *= last
            if q == 2:
                w[0] = 4 - last
            out = iter(tables(s, w))
            assert next(out)[1] > 0 and next(out)[1] > 0
            for _ in range(q + 1):
                next(out)
            for i in range(1, q + 1):
                for j in range(i, q + 1):
                    for _ in range(q):
                        name, t = next(out)
                        assert name == "triple" and t > 0
                        for _ in range(q):
                            next(out)
                    next(out)
                    next(out)
                    name, t = next(out)
                    assert name == "pair" and t > 0
                    short = i % 2 or j % 2
                    for _ in range(1 if short else q + 1):
                        next(out)
                    for _ in range(q - 1):
                        name, t = next(out)
                        assert name == "pair" and t > 0
                        next(out)
                        if not short:
                            for _ in range(q + 1):
                                next(out)
            assert next(out)[0] == "opposite"
    print("strict signs at all six boundary substitutions")


def boundaries():
    examined = 0
    chosen = []
    for q in [2, 3, 4]:
        for last in [1, 2]:
            for a in [1, 2] if q < 4 else [1]:
                for scale in [1, 117]:
                    s = tuple(range(a, a + q - 1)) + (scale * (a + q - 1),)
                    for c0 in product([1, 2, 4], repeat=q - 1):
                        c = c0 + (last,)
                        if sum(c) < 4:
                            continue
                        p = cross(s, c)
                        examined += 1
                        if c0 == (4,) * (q - 1) and a == 1:
                            chosen.append(p)
    p = cross((1, 2, 6, 103579), (37, 41, 23, 1))
    assert len(p) == 103
    print("finite comparisons, plus one 103-colour case", examined)
    count = 0
    for k in range(2, 10):
        for g in nx.nonisomorphic_trees(k):
            for p in chosen:
                f, z = trees.recurse(g, p)
                s = trees.path(p, k)
                assert z >= f >= s
                assert (z == s) == (max(dict(g.degree()).values()) <= 2)
                count += 1
    assert count == 94 * len(chosen)
    print("tree comparisons", count, len(chosen))


def controls():
    for f in ["groups", "paths", "stress_grouped"]:
        out = subprocess.run(
            [sys.executable, "-BO", str(HERE / (f + ".py"))],
            capture_output=True,
            text=True,
        )
        assert out.returncode and "assertions" in out.stderr.lower()
    for f, err in [
        ("groups", "coefficient or strict sign"),
        ("paths", "negative coefficient"),
    ]:
        out = subprocess.run(
            [
                sys.executable,
                "-B",
                str(HERE / (f + ".py")),
                "--groups",
                "3",
                "--mutate",
            ],
            capture_output=True,
            text=True,
        )
        assert out.returncode and err in out.stderr
    print("three optimization refusals and two mutations detected (reversed triple test, exchanged opposite-arm weights)")


if __name__ == "__main__":
    controls()
    strict()
    boundaries()
