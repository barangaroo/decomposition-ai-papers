"""An independent path-moment computation for the six families of multiplicities."""

from functools import cache
from itertools import product, combinations_with_replacement
from time import monotonic
import argparse
import sys

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def walks(s, w, N):
    # [1-sum_i w_i z/(1+s_i z)]^{-1}. Store the prefix of each geometric convolution.
    v = [1]
    g = [0] * len(s)
    for k in range(N):
        g = [v[-1] - a * b for a, b in zip(s, g)]
        v.append(sum(a * b for a, b in zip(w, g)))
    return v


def tables(s, w, mutate=False):
    n = len(s)
    B = sum(w)
    T = walks([1] + s, [1] + w, 4 * n + 4)
    F = walks(s, w, 4 * n + 4)
    h = [1]
    low = [1]
    for i in range(1, 2 * n + 2):
        h.append(T[i] - h[-1])
        low.append(F[i] - s[0] * low[-1])
    I = range(1, n + 1)
    J = range(n)
    K = range(1, n + 2)
    P = {i: B * T[i] - T[i + 1] for i in K}
    W = P[1]
    N = W * T[2] - B * P[2]
    yield "path", N
    yield "path", P[2]
    for k in K:
        yield "path", P[k] * T[2] - P[2] * T[k]

    @cache
    def m(k, *arms):
        if not arms:
            return F[k + 1]
        if tuple(sorted(arms)) != arms:
            return m(k, *sorted(arms))
        if not arms[0]:
            return m(k, *arms[1:])
        return h[arms[0] - 1] * m(k, *arms[1:]) + m(k + 1, arms[0] - 1, *arms[1:])

    for i, j in combinations_with_replacement(I, 2):
        k = i + j
        for t in I:
            U = (h[i] * h[j] - h[k]) * h[t]
            diff = m(0, k, t) - m(0, i, j, t)
            yield "triple", diff
            for a in J:
                yield (
                    "triple",
                    B * P[2] * (m(a + 1, i, j, t) - m(a + 1, k, t) + U * F[a + 1])
                    - N * F[a + 1] * diff,
                )

        H = m(0, i, j)
        d = h[k + 1] - H

        def line(a):
            p = B * F[a + 1] - (F[a + 2] + F[a + 1])
            edge = h[i] * h[j] * F[a + 1] + m(a + 1, i, j)
            return p, d * F[a + 1] + edge - m(a, k + 1), H * F[a + 1] - edge

        g, l, c = line(0)
        assert g == W
        yield "pair", g * H - B * c
        yield "pair", c
        yield "pair", d
        path = [(P[t], d * T[t], H * T[t] - T[t + k + 1]) for t in K]
        use = not (i % 2 or j % 2)
        if use:
            for r, y, v in path:
                yield "pair", g * v - r * c
        else:
            yield "pair", l * P[2] - W * d * T[2]
        for a in range(1, n):
            p, z, u = line(a)
            area = g * z - l * p
            yield "pair", area
            yield "pair", area * path[1][2] - (g * u - c * p) * path[1][1]
            if use:
                for r, y, v in path:
                    yield (
                        "pair",
                        g * (z * v - u * y) + l * (u * r - p * v) + c * (p * y - z * r),
                    )

    def choose(i, j):
        if i > j:
            return choose(j, i)[::-1]
        if i == 1:
            return 1, 0
        if i == j:
            return 1, 1
        if i == 2 and j == 4:
            return 1, 2
        if i == 2 and j == 3:
            return (h[2], 2 * B**2)[:: -1 if mutate else 1]
        assert i == 3 and j == 4
        return 2 * B**2, 2 * h[2]

    for i, j in product(I, repeat=2):
        p, b = choose(i, j)
        C = B * P[2] * h[j]

        def entry(u, v):
            l = [h[v] * m(a, u) for a in J]
            r = [C * h[u] * m(a, v) for a in J]
            middle = [C * m(1 + a, u, v) for a in range(2 * n - 1)]
            yield 0
            yield from l
            yield from r
            for a, k in product(J, repeat=2):
                yield N * m(k, j) * l[a] + low[a] * r[k] + middle[a + k]

        for old, L, R in zip(
            entry(i, j), entry(i + j, 0), entry(0, i + j), strict=True
        ):
            yield "opposite", p * (old - L) + b * (old - R)


def check(n, last, sage=False, mutate=False):
    names = list("abcdef"[: min(n, 3) + n - 1])
    if sage:
        from sage.all import PolynomialRing, QQ

        R = PolynomialRing(QQ, names=names)
        one = R.one()
    else:
        from flint import fmpz_mpoly_ctx

        R = fmpz_mpoly_ctx.get(tuple(names))
        one = R.constant(1)
    x = list(R.gens())
    s = [one] if n == 4 else []
    while len(s) < n:
        s.append((s[-1] if s else one) + x.pop(0))
    w = [a + b for a, b in zip(s[:-1], x)]
    if n == 2:
        w[0] += (3 - last) * s[0]
    w.append(last * s[-1])
    totals = {}
    start = monotonic()
    for label, f in tables(s, w, mutate):
        if label not in totals:
            print(n, last, label, flush=True)
        a, b, c = totals.get(label, (0, 0, 0))
        if f:
            co = f.coefficients() if sage else f.coeffs()
            assert min(co) > 0, ("negative coefficient", n, last, label, a, min(co))
            if sage:
                assert all(t.denominator() == 1 for t in co)
            b += len(co)
            c = max(c, int(f.total_degree()))
        totals[label] = a + 1, b, c
    assert sum(t[0] for t in totals.values()) == {2: 82, 3: 281, 4: 764}[n]
    assert (
        sum(t[1] for t in totals.values())
        == {
            (2, 1): 11283,
            (2, 2): 12267,
            (3, 1): 2056407,
            (3, 2): 2089028,
            (4, 1): 62986835,
            (4, 2): 63688528,
        }[n, last]
    ), totals
    print(n, last, totals, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sage", action="store_true")
    p.add_argument("--mutate", action="store_true")
    p.add_argument(
        "--groups", type=int, choices=[2, 3, 4], nargs="+", default=[2, 3, 4]
    )
    args = p.parse_args()
    for n in args.groups:
        for last in [1, 2]:
            check(n, last, args.sage, args.mutate)
    assert not args.mutate
    print("Path-series recomputation confirmed all tests for", args.groups, "distinct ordinary weights.")
