"""Four colours: break small-instance assumptions, test the merge identity and the two-arm algebra."""

from functools import cache
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
import subprocess
import sys

import networkx as nx
import sympy as sp

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

DIR = Path(__file__).resolve().parent
PAL = (
    (1, 1, 1, 1),
    (1, 2, 2, 2),
    (1, 1, 2, 3),
    (1, 2, 3, 4),
    (2, 3, 3, 11),
    (1, 2, 3, 10000),
    (3, 5, 30, 41),
    (100, 101, 102, 103),
)


@cache
def path(a, n):
    v = [1] * len(a)
    for _ in range(n - 1):
        s = sum(x * y for x, y in zip(a, v))
        v = [s - x * y for x, y in zip(a, v)]
    return sum(x * y for x, y in zip(a, v))


def sizes(T):
    v = list(T)
    edges = list(T.edges())
    for mask in range(1 << len(v)):
        sel = {u for i, u in enumerate(v) if mask >> i & 1}
        if all(u not in sel or w not in sel for u, w in edges):
            yield (
                len(sel),
                tuple(map(len, nx.connected_components(T.subgraph(set(v) - sel)))),
            )


def recurse(T, a):
    # Work before sorting or scaling, with formal polynomials of unbounded degree.
    t, *u = a

    def total(poly):
        return sum(p * path(tuple(u), k + 1) for k, p in enumerate(poly))

    def visit(x, y):
        h, p, raw = 1, [1], list(a)
        for z in T[x]:
            if z == y:
                continue
            g, q, w = visit(z, x)
            raw = [r * (sum(w) - c) for r, c in zip(raw, w)]
            h *= total(q)
            m = [t * g] + q
            out = [0] * (len(p) + len(m) - 1)
            for i, b in enumerate(p):
                for j, c in enumerate(m):
                    out[i + j] += b * c
            p = out
        return h, p, raw

    h, p, raw = visit(next(iter(T)), None)
    return t * h + total(p), sum(raw)


def full(T, a):
    order = list(T)
    ix = {v: i for i, v in enumerate(order)}
    edges = [(ix[u], ix[v]) for u, v in T.edges()]
    return sum(
        prod(a[k] for k in v)
        for v in product(range(len(a)), repeat=len(T))
        if all(v[i] != v[j] for i, j in edges)
    )


def tree_check():
    shapes = checks = brute = 0
    for n in range(1, 12):
        for T in [nx.path_graph(1)] if n == 1 else nx.nonisomorphic_trees(n):
            shapes += 1
            small = list(sizes(T))
            for a in PAL:
                f, z = recurse(T, a)
                direct = sum(
                    a[0] ** k * prod(path(a[1:], m) for m in part) for k, part in small
                )
                assert f == direct and z >= f >= path(a, n)
                assert (z == path(a, n)) == (
                    a[0] == a[-1] or max(dict(T.degree()).values()) <= 2
                )
                checks += 1
                if n <= 6:
                    assert z == full(T, a)
                    brute += 1
    assert (shapes, checks, brute) == (436, 3488, 112)
    print("trees, independent-set checks, brute counts", shapes, checks, brute)


def merge_check():
    n = 0
    for r in range(3, 10):
        for a in (
            (1,) * r,
            tuple(range(1, r + 1)),
            (1,) * (r - 1) + (10**5,),
            (3,) * 2 + tuple(range(5, r + 3)),
        ):
            t, *u = a

            def act(v):
                s = sum(x * y for x, y in zip(u, v))
                return tuple(s - x * y for x, y in zip(u, v))

            unit = (1,) * len(u)
            raw = [(1, unit)]
            coeff = [(1,)]
            b = [(0,) * len(u)]
            for _ in range(22):
                h, v = raw[-1]
                coeff.append((t * h,) + coeff[-1])
                raw.append(
                    (sum(x * y for x, y in zip(u, v)), tuple(x + t * h for x in act(v)))
                )
                b.append(tuple(h - s * x for s, x in zip(u, b[-1])))
            for i, j in combinations_with_replacement(range(1, 12), 2):
                v = [0] * len(u)
                for coef in reversed(coeff[i]):
                    v = [x + coef * y for x, y in zip(act(v), raw[j][1])]
                f = [(s - t) * x * y for s, x, y in zip(u, b[i], b[j])]
                assert raw[i][0] * raw[j][0] - raw[i + j][0] == sum(
                    x * y for x, y in zip(u, f)
                )
                assert [x - z for x, z in zip(v, raw[i + j][1])] == [-t * x for x in f]
                assert min(f) >= 0
                n += 1
    assert n == 1848
    print("merge identities", n)


def secant_algebra():
    # Section 5 of the four-colour proof: with lambda = beta - gamma*rho and Pi(Y) = B F(Y) - F(MY),
    # (H-gamma) F(Y) - lambda Pi(Y) = (H-gamma-B lambda) F(Y) + lambda F(MY), and the coefficient
    # H - gamma - B lambda equals H - B beta + gamma (B rho - 1).
    H, g, beta, rho, Bv, FY, FMY = sp.symbols("H gamma beta rho B FY FMY")
    lam = beta - g * rho
    lhs = (H - g) * FY - lam * (Bv * FY - FMY)
    assert sp.expand(lhs - ((H - g - Bv * lam) * FY + lam * FMY)) == 0
    assert sp.expand((H - g - Bv * lam) - (H - Bv * beta + g * (Bv * rho - 1))) == 0
    # Excess over the path benchmark when lambda >= 0, written as three nonnegative products.
    x, y, a, z, h, b = sp.symbols("x y a z h b")
    excess = (h - g) * x - (a - g * z) * (b * x - y)
    terms = [g * (b * z - 1) * x, (a - g * z) * y, (h - b * a) * x]
    assert sp.expand(excess - sum(terms)) == 0
    for u in terms:
        assert sp.expand(excess - sum(terms) + u) != 0
    print("two-arm algebra and the three-term excess identity checked")


def controls():
    for f in ("four_signs.py", "stress_four.py", "four_matrix.py"):
        test = subprocess.run(
            [sys.executable, "-B", "-O", str(DIR / f)], capture_output=True, text=True
        )
        assert test.returncode and "assertions" in test.stderr.lower(), test.stderr
    test = subprocess.run(
        [sys.executable, "-B", str(DIR / "four_signs.py"), "--mutate"],
        capture_output=True,
        text=True,
    )
    assert test.returncode and "negative coefficient" in test.stderr
    test = subprocess.run(
        [sys.executable, "-B", str(DIR / "four_matrix.py"), "--mutate"],
        capture_output=True,
        text=True,
    )
    assert test.returncode and "sign violation" in test.stderr
    test = subprocess.run(
        [sys.executable, "-B", str(DIR / "four_signs.py"), "--vanish"],
        capture_output=True,
        text=True,
    )
    assert test.returncode and "strict slope test vanishes" in test.stderr
    print("three optimization refusals, changed-weight controls in both programs and a vanishing strict test rejected")


if __name__ == "__main__":
    controls()
    secant_algebra()
    merge_check()
    tree_check()
