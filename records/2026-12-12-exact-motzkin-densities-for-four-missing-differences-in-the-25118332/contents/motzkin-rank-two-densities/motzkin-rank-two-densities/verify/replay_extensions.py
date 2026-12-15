"""Independent verification of extensions.jsonl, using only the standard library."""

import csv
import json
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path

from replay import area, radius, scalar

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("enable assertions")


def contact(M, rho, u, w):
    assert gcd(*u) == 1 and len(u) == len(w) == 2
    assert all((sum(row) - x) % 2 == 0 for row, x in zip(zip(*M), w))
    active = False
    for m in M:
        if not any(m):
            continue
        lhs = abs(area(m, w))
        rhs = rho * sum(abs(area(m, x)) for x in M)
        if scalar(m, u) == 0:
            assert lhs == rhs
            active = True
        else:
            assert lhs < rhs
    assert active


def obstruction(M, rho, cert):
    u, v = cert["normals"]
    w, z = cert["points"]
    contact(M, rho, u, w)
    contact(M, rho, v, z)
    D = abs(area(u, v))
    assert D == cert["divisor"] > 1 and abs(area(w, z)) == 2
    P = [(scalar(u, x), scalar(v, x)) for x in M]
    mixed = [(x, y) for x, y in P if x * y]
    assert len(mixed) == 2 and all(gcd(x, D) == 1 for x, _ in mixed)
    assert {x * y > 0 for x, y in mixed} == {True, False}
    # No short period. Dot products with two independent columns determine the multiplier.
    a, b = next((a, b) for a, b in product(M, repeat=2) if area(a, b))
    det = area(a, b)
    for i, j in product(range(-4, 5), repeat=2):
        if not i and not j:
            continue
        x, y = i * b[1] - j * a[1], j * a[0] - i * b[0]
        if x % det == y % det == 0:
            assert sum(abs(scalar((x // det, y // det), m)) for m in M) > 4
    # For g divisible by D the two frame axes suffice.
    assert D == abs(area(u, v))
    p, q = [sum(row) % 2 for row in zip(*M)]
    U, V = [sum(abs(z) for z in coords) for coords in zip(*P)]
    for i in range(-U, U + 1):
        if abs(i) >= rho * U:
            continue
        for j in range(-V, V + 1):
            if abs(j) < rho * V:
                assert (i * v[1] - j * u[1] - D * p) % (2 * D) or (
                    j * u[0] - i * v[0] - D * q
                ) % (2 * D)
    return D


def accepted(M, g, rho, record):
    words = record["words"]
    assert 2 <= len(words) <= 3
    assert all(
        len(ray) == 2 and len(co) == len(M) and all(type(x) is int for x in ray + co)
        for ray, co in words
    )
    for i, m in enumerate(M):
        for j in (0, 1):
            assert sum(ray[j] * co[i] for ray, co in words) == m[j] * g
    # Test the two strips on the actual comparison matrix, by inverse projection.
    B = [tuple(x * sum(map(abs, co)) for x in ray) for ray, co in words]
    u, v = record["pair"]
    d = abs(area(u, v))
    assert d and gcd(*u) == gcd(*v) == 1
    h, k = [rho * sum(abs(scalar(a, x)) for x in B) / g for a in (u, v)]
    p, q = [sum(row) % 2 for row in zip(*B)]
    t = record["threshold"]
    assert k <= t
    for i in range(-int(h), int(h) + 1):
        if abs(i) >= h:
            continue
        for j in range(1 - t, t):
            assert (i * v[1] - j * u[1] - d * p) % (2 * d) or (
                j * u[0] - i * v[0] - d * q
            ) % (2 * d)


def excluded(M, g, rho, cert):
    u = cert["normal"]
    contact(M, rho, u, cert["point"])
    # Choose a reflected completion independently of the generator.
    r = max(map(abs, u))
    t = next(v for v in product(range(-r, r + 1), repeat=2) if area(u, v) == -1)
    P = [(abs(scalar(u, m)), scalar(t, m) * (-1 if scalar(u, m) < 0 else 1)) for m in M]
    h = sum(x for x, _ in P)
    ysum = sum(y for _, y in P)
    tests = [i for i in range(-h, h + 1, 2) if abs(i) < rho * h]
    assert tests
    # Use the largest individual horizontal component to bound |a*y-b*x|.
    X, Y = max(P)
    p, q = rho.numerator, rho.denominator
    for a in range(1, g * X + 1):
        for b in range((a * (p * Y - q)) // (p * X), (a * (p * Y + q)) // (p * X) + 1):
            if gcd(a, b) != 1:
                continue
            lower = sum(abs(a * y - b * x) for x, y in P)
            if p * lower > q * a:
                continue
            threshold = a
            for i in tests:
                y = b * i // a
                y -= (y - ysum) % 2
                threshold = min(threshold, abs(a * y - b * i), abs(a * (y + 2) - b * i))
            if lower * p > threshold * q:
                continue
            for delta in range(1 - a, a):
                c = (-delta * pow(b, -1, a)) % a or a
                cost = 0
                for x, y in P:
                    z = g * (a * y - b * x)
                    j = next(
                        (j for j in range(g * x // c + 1) if (g * x - c * j) % a == 0),
                        None,
                    )
                    if j is None:
                        break
                    cost += abs(j * delta) + abs(z - j * delta)
                    if cost * p > threshold * q * g:
                        break
                else:
                    raise AssertionError((a, b, c, delta, "missed comparison"))


def check_floor(M, g, rho, w):
    u, t = w["frame"]
    assert abs(area(u, t)) == 1
    X = [abs(scalar(u, m)) * g for m in M]
    Y = [scalar(t, m) * g * (-1 if scalar(u, m) < 0 else 1) for m in M]
    (a, b), (c, d), (zero, e) = w["source"]
    k, l = w["increments"]
    alpha, beta = map(F, w["mix"])
    assert all(
        type(x) is int
        for x in [
            *u,
            *t,
            a,
            b,
            c,
            d,
            zero,
            e,
            k,
            l,
            w["first"],
            w["tested"],
            w["threshold"],
        ]
    )
    assert zero == 0 and min(a, c, e) > 0 and a + c == sum(X)
    P = [(x, y) for x, y in zip(X, Y) if x]
    assert len(P) == 3 and b + d + k + l == sum(y for x, y in P)
    assert e == sum(abs(y) for x, y in zip(X, Y) if x == 0) + abs(k) + abs(l)
    i = w["first"]
    assert 0 <= i < 3
    x, y = P[i]
    assert 0 < x <= a and min(0, k * a) <= a * y - b * x <= max(0, k * a)
    assert 0 <= alpha <= 1 and 0 <= beta <= 1
    assert (alpha * (a - x) + beta * c, alpha * (b + k - y) + beta * (d + l)) == P[
        (i + 1) % 3
    ]
    assert w["tested"] in (0, 1)
    if w["tested"]:
        a, b, c, d = c, d, a, b
    D = a * d - b * c
    assert w["threshold"] > 0
    h = rho * (a + c) / g
    width = rho * (abs(D) + a * e) / g
    T = w["threshold"]
    assert width <= T
    for h1 in range(-a - c, a + c + 1, 2):
        if abs(h1) >= h:
            continue
        h2 = b * h1 // a
        h2 -= (h2 - b - d - e) % 2
        assert min(abs(a * j - b * h1) for j in (h2, h2 + 2)) >= T


def last_four(M, g, rho, cert):
    # For these four cases a unit contact coordinate gives an immediate completion.
    u, w = cert["normal"], cert["point"]
    contact(M, rho, u, w)
    assert g >= 3
    # Explicit short-period exclusion using two independent projections.
    r, s = next((x, y) for x, y in product(M, repeat=2) if area(x, y))
    for i, j in product(range(-1, 2), repeat=2):
        if not i and not j:
            continue
        v = (i * s[1] - j * r[1], j * r[0] - i * s[0])
        assert g * sum(abs(scalar(v, m)) for m in M) > 4 * abs(area(r, s)) or any(
            x % area(r, s) for x in v
        )
    h = scalar(u, w)
    assert abs(h) > 1
    t = next(x for x in product(range(-1, 2), repeat=2) if scalar(x, w) == 1)
    dual = (-w[1], w[0])
    A = [(scalar(t, m), scalar(dual, m)) for m in M]
    ell = area(t, u)
    eps = F(cert["epsilon"])
    assert eps > 0
    for sign in (-1, 1):
        end = (sign - F(ell, h) * eps, eps)
        for x in A:
            assert abs(area(x, end)) <= rho * sum(abs(area(x, y)) for y in A)
    for p in range(2, int(2 / eps) + 1):
        for k in range(p):
            B = [(x + k * y, p * y) for x, y in A]
            assert radius(B) < rho
    # Enumerate the other column and vertical lengths directly, without the congruence shortcut.
    t = next(x for x in product(range(-12, 13), repeat=2) if area(u, x) == 1)
    X = [g * abs(scalar(u, m)) for m in M]
    Y = [g * scalar(t, m) * (-1 if scalar(u, m) < 0 else 1) for m in M]
    H, J = sum(X), sum(Y)
    tau = rho / g
    assert tau * H > 1 and (tau * H).denominator == 1
    vert = sum(abs(y) for x, y in zip(X, Y) if not x)
    assert vert > 0
    candidates = 0
    for a in range(1, H + 1):
        c = H - a
        for b in range((a * J - int(a / tau)) // H, (a * J + int(a / tau)) // H + 1):
            T = min(
                abs((a * J - b * i + a) % (2 * a) - a)
                for i in range(2 - int(tau * H), int(tau * H), 2)
            )
            limit = int(T / tau)
            lower = sum(abs(a * y - b * x) for x, y in zip(X, Y))
            if limit < lower:
                continue
            candidates += int(gcd(a, b) == 1)
            for d in (
                range((b * c - limit) // a, (b * c + limit) // a + 1) if c else [0]
            ):
                det = abs(a * d - b * c)
                e = (limit - det) // a
                e -= (e + b + d - J) % 2
                if e < vert or det + a * e < lower:
                    continue
                assert sum(abs(c * y - d * x) for x, y in zip(X, Y)) > det + c * e
    assert candidates == cert["rays"]


def run():
    with (ROOT / "panel.csv").open() as f:
        panel = {int(row["id"]): row for row in csv.DictReader(f)}
    expected = {
        (i, g)
        for i, row in panel.items()
        for g in (range(3, int(row["cutoff"]), 2) if row["cutoff"] else [None])
    }
    counts = Counter()
    gaps = {}
    for line in (ROOT / "extensions.jsonl").read_text().splitlines():
        record = json.loads(line)
        i, g = record["id"], record.get("g")
        expected.remove((i, g))
        row = panel[i]
        M = literal_eval(row["columns"])
        rho = F(row["rho"])
        assert radius(M) == rho
        if g is None:
            D = obstruction(M, rho, record["rigidity"])
            counts["rigidity"] += 1
            print(i, "divisor", D)
        elif "excluded" in record:
            excluded(M, g, rho, record["excluded"])
            counts["excluded"] += 1
            if "nonlinear" in record:
                check_floor(M, g, rho, record["nonlinear"])
                counts["nonlinear"] += 1
            else:
                last_four(M, g, rho, record["single"])
                gaps.setdefault(i, []).append(g)
        else:
            accepted(M, g, rho, record)
            counts[record["method"]] += 1
    assert not expected and sum(map(len, gaps.values())) == 4
    assert counts == {
        "rigidity": 9,
        "excluded": 52,
        "nonlinear": 48,
        "variable directions": 44,
        "signed words": 191,
    }
    print(dict(counts))
    print("remaining odd scales beyond one for rows with a cutoff", gaps)


if __name__ == "__main__":
    run()
