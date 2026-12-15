"""Sharp comparisons with three generators. See RIGIDITY.md and DIRECTIONS.md."""

from itertools import combinations, product
from math import ceil, gcd

import rank_two as R


def contacts(M, rho):
    """Find a parity witness in the relative interior of each touched facet."""
    N = R.normals(M)
    ranges = []
    for row in zip(*M):
        mass = sum(map(abs, row))
        b = int(rho * mass)
        ranges.append(range(-b + (mass + b) % 2, b + 1, 2))
    result = {}
    for w in product(*ranges):
        if all(abs(R.dot(w, u)) <= rho * n for u, n in N.items()):
            active = [u for u, n in N.items() if abs(R.dot(w, u)) == rho * n]
            if len(active) == 1:
                result[active[0]] = w
    return result


def short_period(M, g):
    """Return a nonzero target period of l1 length <= 4, or None."""
    a, b = max(combinations(M, 2), key=lambda ab: abs(R.det(*ab)))
    D = R.det(a, b)
    limit = 4 // g
    for i, j in product(range(-limit, limit + 1), repeat=2):
        x = i * b[1] - j * a[1]
        y = j * a[0] - i * b[0]
        if (x or y) and x % D == y % D == 0:
            p = [g * R.dot(m, (x // D, y // D)) for m in M]
            if sum(map(abs, p)) <= 4:
                return p
    return None


def rigidity(M, g, faces):
    """Sufficient hypotheses for the two-contact obstruction."""
    for u, v in combinations(faces, 2):
        D = abs(R.det(u, v))
        if g % D == 0:
            continue
        mixed = [(R.dot(u, m), R.dot(v, m)) for m in M if R.dot(u, m) * R.dot(v, m)]
        if (
            len(mixed) == 2
            and all(gcd(x, D) == 1 for x, _ in mixed)
            and mixed[0][0] * mixed[0][1] * mixed[1][0] * mixed[1][1] < 0
            and short_period(M, g) is None
        ):
            return {"normals": [u, v], "points": [faces[u], faces[v]], "divisor": D}
    return None


def search(M, u, rho, g):
    """Exhaust directions for a forced normal. Expects no matching odd walk."""
    r, s = R.bezout(*u)
    t = (-s, r)
    signed = [1 if R.dot(u, m) >= 0 else -1 for m in M]
    X = [abs(R.dot(u, m)) for m in M]
    Y = [R.dot(t, m) * sign for m, sign in zip(M, signed)]
    U = sum(X)
    H = rho * U
    end = ceil(H) - 1
    tests = range(-end + (U + end) % 2, end + 1, 2)
    if not tests:
        raise ValueError("first direction alone has a matching odd walk")
    p, q = rho.numerator, rho.denominator
    for a in range(1, g * max(X) + 1):
        den = p * U
        mid = a * sum(Y) * p
        for b in range(-((a * q - mid) // den), (mid + a * q) // den + 1):
            if gcd(a, b) != 1:
                continue
            z = [a * y - b * x for x, y in zip(X, Y)]
            n = sum(map(abs, z))
            if n * p > a * q:
                continue
            T = min(abs((a * sum(Y) - b * i + a) % (2 * a) - a) for i in tests)
            if T * q < n * p:
                continue
            for c in range(1, a + 1):
                h = gcd(a, c)
                if any(g * x % h for x in X):
                    continue
                inv = pow(c // h, -1, a // h)
                js = [g * x // h * inv % (a // h) for x in X]
                if any(c * j > g * x for j, x in zip(js, X)):
                    continue
                for delta in ((-b * c) % a, (-b * c) % a - a):
                    length = sum(
                        abs(g * y - j * delta) + abs(j * delta) for y, j in zip(z, js)
                    )
                    if p * length > q * g * T:
                        continue
                    d = (delta + b * c) // a
                    hs = [(g * x - c * j) // a for x, j in zip(X, js)]
                    ks = [g * y - b * h0 - d * j for y, h0, j in zip(Y, hs, js)]
                    plan = []
                    for (i, j), coeff in zip(((a, b), (c, d), (0, 1)), (hs, js, ks)):
                        if any(coeff):
                            ray = (t[1] * i - u[1] * j, u[0] * j - t[0] * i)
                            plan.append((ray, [x * y for x, y in zip(coeff, signed)]))
                    v = tuple(a * y - b * x for x, y in zip(u, t))
                    return {"pair": (u, v), "threshold": T, "words": plan}
    return None


def single_obstruction(M, g, rho, u, w):
    """Two exact exclusions for a single contact. None means inconclusive."""
    if short_period(M, g) is not None:
        return None
    # Normalize w. The second row kills w and the determinant is one.
    r, s = R.bezout(*w)
    change = ((r, s), (-w[1], w[0]))
    h = R.dot(u, w)
    ell = -u[0] * s + u[1] * r
    if abs(h) <= 1:
        return None
    base = [(R.dot(change[0], m), R.dot(change[1], m)) for m in M]
    N = R.normals(base)
    eps = min(
        (rho * n - abs(i)) * abs(h) / abs(h * j - i * ell)
        for (i, j), n in N.items()
        if h * j != i * ell
    )
    if eps <= 0:
        return None
    for p in range(2, int(2 / eps) + 1):
        for k in range(p):
            # Try the nearest odd first coordinates to the midpoint.
            center = 2 * (h * k - ell) // (h * p)
            if not any(
                all(
                    abs(i * (x * p - 2 * k) + 2 * j) < rho * n * p
                    for (i, j), n in N.items()
                )
                for x in range(center - 2, center + 3)
                if x % 2
            ):
                return None
    r, s = R.bezout(*u)
    X = [g * abs(R.dot(u, m)) for m in M]
    Y = [g * R.dot((-s, r), m) * (-1 if R.dot(u, m) < 0 else 1) for m in M]
    H, J = sum(X), sum(Y)
    tau = rho / g
    p, q = tau.numerator, tau.denominator
    if tau * H <= 1:
        return None
    candidates = 0
    for a in range(1, H + 1):
        for b in range(
            -((q * a - p * a * J) // (p * H)), (q * a + p * a * J) // (p * H) + 1
        ):
            if gcd(a, b) != 1:
                continue
            lower = sum(abs(a * y - b * x) for x, y in zip(X, Y))
            upper = R.threshold((H, J), (1, 0), (-b, a), tau * H) * q // p
            if lower > upper:
                continue
            candidates += 1
            for sign in (-1, 1):
                if lower + (sign * (a * J - b * H) - lower) % (2 * a) <= upper:
                    return None
    return {"normal": u, "point": w, "epsilon": str(eps), "rays": candidates}
