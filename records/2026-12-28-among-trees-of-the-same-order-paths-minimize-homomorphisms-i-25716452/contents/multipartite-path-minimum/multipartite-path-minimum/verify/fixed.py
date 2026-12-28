"""Second, direct check of the sufficient conditions for a rational palette.
Join the unreduced path fragments at roots, without any divided differences.
"""

from functools import cache
from itertools import combinations_with_replacement, product
from fractions import Fraction
from flint import fmpq
import sys

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def component_table(a, limit):
    v = [1] * len(a)
    F = [1]
    for _ in range(limit):
        y = [b * t for b, t in zip(a, v)]
        F.append(sum(y))
        v = [F[-1] - z for z in y]
    return F


def verify(a):
    n = len(a)
    S = component_table(a, 4 * n + 2)
    L = component_table(a[1:], 4 * n + 2)
    B = L[1]
    I = range(1, n)
    J = range(n - 1)
    K = range(1, n + 1)
    gap = [0] + [B * S[k] - S[k + 1] for k in K]
    W = gap[1]
    tau = W * S[2] / gap[2] - B
    assert min(gap[1:]) > 0 and tau >= 1
    assert all(W * S[k] / gap[k] - B <= tau for k in K)
    h = [1]
    end = [1]
    for i in range(1, 2 * n + 2):
        h.append(S[i] - h[-1])
        end.append(L[i] - a[1] * end[-1])

    # Tuple (h, k, arms) means scalar h and polynomial z^k times the given path polynomials.
    # A negative k denotes the zero polynomial.
    @cache
    def mass(k, arms):
        if k < 0:
            return 0
        if not arms:
            return L[k + 1]
        i = arms[0]
        if i == 0:
            return mass(k, arms[1:])
        return h[i - 1] * mass(k, arms[1:]) + mass(k + 1, (i - 1,) + arms[1:])

    def E(X):
        return mass(X[1], tuple(sorted(X[2])))

    def arm(X, i):
        return X[0] * h[i], X[1], X[2] + (i,)

    def join(U, Z):
        v = U[0] * E(Z) + Z[0] * E(U)
        if min(U[1], Z[1]) < 0:
            return v
        return v + mass(1 + U[1] + Z[1], tuple(sorted(U[2] + Z[2])))

    def V(*x):
        v = (1, 0, ())
        for i in x:
            v = arm(v, i)
        return v

    rays = [(0, k, ()) for k in J]
    for i, j in combinations_with_replacement(I, 2):
        D = V(i, j)
        other = V(i + j)
        for k in I:
            u, v = arm(D, k), arm(other, k)
            assert E(u) < E(v)
            for x in rays:
                z = (tau * E(x) / B, x[1], ())
                assert join(u, z) >= join(v, z), ("triple", i, j, k, x)
        m = i + j + 1
        H = E(D)
        d = E(other) - H
        assert d > 0
        beta = (H * B - join(D, rays[0])) / W
        assert H >= B * beta >= 0
        g = 0
        for x in rays:
            p = B * E(x) - join(V(), x)
            c = H * E(x) - join(D, x)
            l = d * E(x) + join(D, x) - join(other, x)
            if x[1] == 0:
                rho = l / (d * W)
            slope = l / d - rho * p
            assert slope >= 0
            if not slope:
                assert c <= beta * p
            else:
                g = max(g, (c - beta * p) / slope)
        for l in K:
            assert H * S[l] - beta * gap[l] >= S[l + m]
            assert (H - g) * S[l] >= S[l + m]
            assert (H - g) * S[l] - (beta - g * rho) * gap[l] >= S[l + m]
    e = (1, -1, ())
    left = [e] + [(end[k], k, ()) for k in J]
    intervals = 0
    for i, j in product(I, repeat=2):
        right = [e] + [(tau * E(arm(x, j)) / (B * h[j]), x[1], ()) for x in rays]
        lo, hi = 0, 1
        for U, Z in product(left, right):
            a0 = join(arm(U, i), arm(Z, j))
            x = join(arm(U, i + j), Z)
            y = join(U, arm(Z, i + j))
            if x == y:
                assert a0 >= y
            elif x < y:
                lo = max(lo, (y - a0) / (y - x))
            else:
                hi = min(hi, (a0 - y) / (x - y))
        assert lo <= hi, ("opposite", i, j, lo, hi)
        intervals += 1
    print(n, intervals, "feasible intervals and direct comparisons passed")


def replay(p):
    a = sorted(map(Fraction, p))
    if not a or a[0] <= 0:
        raise ValueError("Expected positive rational weights.")
    if len(a) < 3:
        raise ValueError("At least three colours are required; with two colours a nonpath can tie with the path.")
    while len(a) > 4 and sum(a) < 3 * a[-1]:
        w = [x / a[0] for x in a]
        verify([fmpq(x.numerator, x.denominator) for x in w])
        a = a[1:]
    print("base order or spectral condition", len(a))


if __name__ == "__main__":
    try:
        replay(sys.argv[1:] or [1, 2, 3, 4, 5, 6, 7, 8, 9, 100, 150, 10000])
    except ValueError as err:
        raise SystemExit("Rejected: " + str(err))
