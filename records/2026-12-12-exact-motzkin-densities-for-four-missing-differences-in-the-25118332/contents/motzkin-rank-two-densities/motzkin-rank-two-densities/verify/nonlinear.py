"""Three-generator comparison by coupled unit steps. See NONLINEAR.md."""

from fractions import Fraction as F
from math import floor

import rank_two as R


def frame_data(M, g, frame):
    u, t = frame
    signs = [1 if R.dot(u, m) >= 0 else -1 for m in M]
    X = [g * s * R.dot(u, m) for s, m in zip(signs, M)]
    Y = [g * s * R.dot(t, m) for s, m in zip(signs, M)]
    return X, Y, signs


def lift(M, g, witness):
    """Evaluate the map on the grid before quotienting, including negative steps."""
    X, Y, signs = frame_data(M, g, witness["frame"])
    (a, b), _, (_, e) = witness["source"]
    k, l = witness["increments"]
    alpha, beta = map(F, witness["mix"])
    active = [i for i, x in enumerate(X) if x]
    inactive = [i for i, x in enumerate(X) if not x]
    h = witness["first"]
    i, j, last = active[h:] + active[:h]
    r = F(a * Y[i] - b * X[i], a * k) if k else F(0)

    def image(x, y, z):
        count, rem = divmod(z, e)

        def advance(n):
            nonlocal rem
            part = min(rem, abs(n))
            rem -= part
            return n * count + (part if n >= 0 else -part)

        K = advance(k)
        L = advance(l)
        out = [0] * len(X)
        for index in inactive:
            out[index] = advance(Y[index])
        out[i] = floor(F(X[i] * x, a) + r * K)
        S = x + K - out[i]
        T = y + L
        out[j] = floor(alpha * S + beta * T)
        out[last] = S + T - out[j]
        return tuple(v * s for v, s in zip(out, signs))

    return image


def mixes(P, a, b, c, d, budget):
    total = sum(y for _, y in P) - b - d
    if abs(total) > budget:
        return
    for i, (x, y) in enumerate(P):
        if x > a:
            continue
        w = a * y - b * x
        x2, y2 = P[(i + 1) % 3]
        start = -((budget - total) // 2) if w <= 0 else (w + a - 1) // a
        for k in range(start, (budget + total) // 2 + 1):
            l = total - k
            if not min(0, k * a) <= w <= max(0, k * a):
                continue
            # Periods of the two counts left after the first floor.
            A, B = a - x, b + k - y
            det = A * (d + l) - c * B
            if det == 0:
                continue
            n = x2 * (d + l) - c * y2
            m = A * y2 - x2 * B
            if min(det, 0) <= min(n, m) <= max(n, m) <= max(det, 0):
                yield i, k, l, str(F(n, det)), str(F(m, det))


def search(M, u, rho, g):
    """Look for three active target coordinates and an integral period frame."""
    r, s = R.bezout(*u)
    t = (-s, r)
    X, Y, _ = frame_data(M, g, (u, t))
    if sum(bool(x) for x in X) != 3:
        return None
    shear = min(y // x for x, y in zip(X, Y) if x)
    t = tuple(v - shear * w for v, w in zip(t, u))
    Y = [y - shear * x for x, y in zip(X, Y)]
    P = [(x, y) for x, y in zip(X, Y) if x]
    H = sum(X)
    total = sum(y for _, y in P)
    base = sum(abs(y) for x, y in zip(X, Y) if not x)
    p, q = rho.numerator, g * rho.denominator
    N = rho * H / g
    if N.denominator != 1 or N <= 1 or (H - int(N)) % 2:
        return None
    for a in range(1, H):
        c = H - a
        for b in range(
            -((a * q - a * total * p) // (p * H)),
            (a * total * p + a * q) // (p * H) + 1,
        ):
            T = min(
                abs((a * sum(Y) - b * i + a) % (2 * a) - a)
                for i in range(2 - int(N), int(N), 2)
            )
            limit = T * q // p - a * base
            if limit < sum(abs(a * y - b * x) for x, y in P):
                continue
            for d in range(-((limit - b * c) // a), (limit + b * c) // a + 1):
                budget = (limit - abs(a * d - b * c)) // a
                for sw, (A, B, C, D) in enumerate(((a, b, c, d), (c, d, a, b))):
                    for i, k, l, alpha, beta in mixes(P, A, B, C, D, budget):
                        e = base + abs(k) + abs(l)
                        if e:
                            return {
                                "frame": [u, t],
                                "source": [(A, B), (C, D), (0, e)],
                                "first": i,
                                "increments": [k, l],
                                "mix": [alpha, beta],
                                "tested": sw,
                                "threshold": T,
                            }
    return None
