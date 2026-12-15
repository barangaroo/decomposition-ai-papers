"""Standalone integer replay for the reported infinite families. No engine imports."""

import csv
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("assertions must be enabled")


def area(x, y):
    return x[0] * y[1] - x[1] * y[0]


def scalar(a, b):
    return a[0] * b[0] + a[1] * b[1]


def index(columns):
    return gcd(*(area(a, b) for a, b in combinations(columns, 2)))


def check_input(M, steps):
    assert index(M) == index(steps) == 1 and len(M) == len(steps) == 4
    assert all(
        sum(m[i] * d[j] for m, d in zip(M, steps)) == 0
        for i, j in product(range(2), repeat=2)
    )


def radius(M):
    # Membership in the scaled polygon from its signed areas, exhaustive coset search.
    box = [range(-s, s + 1, 2) for s in (sum(map(abs, row)) for row in zip(*M))]
    facets = [(x, sum(abs(area(x, y)) for y in M)) for x in M if any(x)]
    return min(max(F(abs(area(x, w)), s) for x, s in facets) for w in product(*box))


def walk(M, rho):
    k = 1 / rho
    assert k.denominator == 1 and k.numerator % 2
    # Two independent columns determine integral row multipliers.
    a, b = max(combinations(M, 2), key=lambda ab: abs(area(*ab)))
    D = area(a, b)
    for i in range(-int(k), int(k) + 1):
        for j in range(-int(k) + abs(i), int(k) - abs(i) + 1):
            x, y = i * b[1] - j * a[1], j * a[0] - i * b[0]
            if (
                x % D == y % D == 0
                and sum(abs(scalar((x // D, y // D), m)) for m in M) == k
            ):
                return
    raise ValueError("missing odd walk")


def check_pair(row, M, rho):
    u, v = map(literal_eval, (row["u"], row["v"]))
    assert gcd(*u) == gcd(*v) == 1
    A = [scalar(u, m) for m in M]
    B = [scalar(v, m) for m in M]
    U, V = sum(map(abs, A)), sum(map(abs, B))
    D = abs(area(u, v))
    assert D > 0
    if row["method"] == "rectangle":
        assert D == 1 and int(row["cutoff"]) == 1
        pairs = sorted((abs(x), y if x >= 0 else -y) for x, y in zip(A, B))
        zero, q = pairs[0]
        assert zero == 0 and q % 2
        (pure,) = [x for x, k in pairs if k == 0]
        assert pure % 2
        (a, b), (a1, b1) = [(x, k) for x, k in pairs if x * k]
        assert a == a1 and b == -b1
        b, q = abs(b), abs(q)
        assert rho == max(
            F(1, 2 * a + pure), F(1, 2 * b + q), F(a + b, 2 * a * b + b * pure + a * q)
        )
        return 0
    if row["method"] == "diamond":
        signs = [x * y for x, y in zip(A, B) if x % 2]
        assert D == 2 and U == V and U >= 4 and U % 2 == 0 and rho * U == 2
        assert len(signs) == 2 and signs[0] * signs[1] < 0 and int(row["cutoff"]) == 1
        return 0
    ell, Q, T, G = map(int, (row["ell"], row["Q"], row["threshold"], row["cutoff"]))
    assert G > 0 and G % 2 and ell > 0 and gcd(ell, D) == 1 and T >= rho * V
    # Cramer's rule tests the third ray really is integral in original coordinates.
    assert (ell * v[1] - Q * u[1]) % D == 0 and (Q * u[0] - ell * v[0]) % D == 0
    p, q = (sum(row) % 2 for row in zip(*M))
    for i in range(-U, U + 1):
        if abs(i) >= rho * U:
            continue
        for j in range(1 - T, T):
            # If (i,j) were the two projections of w, inversion recovers its parity.
            assert (i * v[1] - j * u[1] - D * p) % (2 * D) or (
                j * u[0] - i * v[0] - D * q
            ) % (2 * D)
    for g in range(G, G + 2 * D, 2):
        length = 0
        for x, y in zip(A, B):
            k = next(t for t in range(D) if (g * abs(x) - ell * t) % D == 0)
            h = k if x >= 0 else -k
            assert abs(h * ell) <= g * abs(x) and (g * y - Q * h) % D == 0
            length += abs(g * y - Q * h) + abs(Q * h)
        assert rho * length <= g * T
    return D


def run():
    with (HERE / "census2_B3_N44.tsv").open() as f:
        source = list(csv.DictReader(f, delimiter="\t"))
    with (HERE / "panel.csv").open() as f:
        records = list(csv.DictReader(f))
    assert len(records) == len(source) == 1437
    counts = Counter()
    checked = all_odd = 0
    for i, (row, base) in enumerate(zip(records, source), 1):
        assert int(row["id"]) == i
        M = literal_eval(row["columns"])
        check_input(M, literal_eval(base["D"]))
        rho = F(row["rho"])
        assert radius(M) == rho == 1 - 2 * F(base["kappa"])
        method = row["method"]
        counts[method] += 1
        if method == "unresolved":
            assert not row["cutoff"]
            continue
        all_odd += int(row["cutoff"]) == 1
        if method in ("split", "diamond", "rectangle"):
            checked += check_pair(row, M, rho)
            continue
        assert int(row["cutoff"]) == 1
        if method == "odd walk":
            walk(M, rho)
        elif method == "even":
            assert rho == 0
        else:
            assert method == "lines"
            directions = []
            for m in M:
                if any(m) and all(area(m, b) for b in directions):
                    directions.append(m)
            assert len(directions) <= 3
    print(dict(counts), checked, "split residues")
    assert len(records) - counts["unresolved"] == 1428 and all_odd == 1286
    print(all_odd, "from g=1,", len(records) - counts["unresolved"], "eventually")


if __name__ == "__main__":
    run()
