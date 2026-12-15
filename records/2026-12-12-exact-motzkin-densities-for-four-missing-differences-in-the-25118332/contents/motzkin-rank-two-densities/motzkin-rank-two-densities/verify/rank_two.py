"""Exact rank-two parity and density constructions. Matrices stored by columns."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, gcd


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def mul(x, m):
    return tuple(x * v for v in m)


def bezout(x, y):
    a, b, c, d = 1, 0, 0, 1
    while y:
        q = x // y
        x, y = y, x - q * y
        a, b, c, d = c, d, a - q * c, b - q * d
    if abs(x) != 1:
        raise ValueError("expected primitive vector")
    return a * x, b * x


def normals(M):
    result = {}
    for a, b in M:
        t = gcd(a, b)
        if t:
            u = b // t, -a // t
            u = max(u, mul(-1, u))
            result[u] = sum(abs(dot(m, u)) for m in M)
    if len(result) < 2:
        raise ValueError("relation matrix must have rank two")
    return result


def parity(M):
    return tuple(sum(row) % 2 for row in zip(*M))


def mixed_basis(M):
    """Return S generators and combined basis in the odd, positive-codimension case."""
    rows = list(zip(*M))
    if len(M) < 3 or not any(parity(M)):
        raise ValueError("requires positive codimension and an odd relation")
    i, j = next((i, j) for i, j in combinations(range(len(M)), 2) if det(M[i], M[j]))
    odd = next(v for v in rows if sum(v) % 2)
    units = [
        tuple(int(k == a) for a in range(len(M)))
        for k in range(len(M))
        if k not in (i, j)
    ]
    S = [tuple(x - y for x, y in zip(u, odd)) for u in units]
    b = units[0]
    B = [b] + [tuple(x - sum(v) * y for x, y in zip(v, b)) for v in rows + units[1:]]
    return S, B


def optimum(M):
    """Return rho, w, c. An active facet determines the nonparallel coefficients."""
    N = normals(M)
    s = parity(M)
    if not any(s):
        return F(0), (0, 0), [F(0)] * len(M)
    R = [sum(map(abs, row)) for row in zip(*M)]
    rho, w = min(
        (max(F(abs(dot(u, z)), n) for u, n in N.items()), z)
        for z in product(*(range(-b, b + 1, 2) for b in R))
    )
    u = next(u for u, n in N.items() if abs(dot(u, w)) == rho * n)

    def sign(x):
        return (x > 0) - (x < 0)

    c = [rho * sign(dot(m, u) * dot(u, w)) for m in M]
    j = int(u[1] == 0)
    rem = w[j] - sum(x * m[j] for x, m in zip(c, M))
    mass = sum(abs(m[j]) for m in M if not dot(m, u))
    for i, m in enumerate(M):
        if not dot(m, u):
            c[i] = rem * sign(m[j]) / mass
    assert max(map(abs, c)) == rho and [dot(c, row) for row in zip(*M)] == list(w)
    return rho, w, c


def adapted_basis(M, w, c):
    """Return separate relation basis and generators of a complementary lattice."""
    a, b = bezout(*w)
    rows = [tuple(dot(v, m) for m in M) for v in [(a, b), (-w[1], w[0])]]
    j = next(i for i, x in enumerate(rows[1]) if x)
    i = next(i for i, x in enumerate(c) if x and i != j)
    S = []
    for k in range(len(M)):
        if k not in (i, j):
            q = c[k] / c[i]
            S.append(
                tuple(
                    -q.numerator if h == i else q.denominator if h == k else 0
                    for h in range(len(M))
                )
            )
    return rows, S


def frame(u, v):
    """Find t with |det(u,t)|=1 and v=q*u+D*t."""
    D = abs(det(u, v))
    q = dot(bezout(*u), v) % D
    if 2 * q > D:
        q -= D
    return q, D, tuple((x - q * y) // D for x, y in zip(v, u))


def threshold(s, u, v, limit):
    """Least |v.w| with w of parity s and |u.w| strictly below limit."""
    q, D, _ = frame(u, v)
    p = dot(u, s)
    t = dot(v, s)
    h = ceil(limit) - 1
    return min(
        (
            abs((t + q * (i - p) + D) % (2 * D) - D)
            for i in range(-h + (p + h) % 2, h + 1, 2)
        ),
        default=None,
    )


def split(M, u, v, g, ell, Q):
    """Directions and signed words. Return None if the u-length would grow."""
    q, D, t = frame(u, v)
    if g < 1 or g % 2 != 1 or ell < 1 or gcd(ell, D) != 1 or (Q - ell * q) % D:
        raise ValueError("inadmissible split")

    def back(a, b):
        e = det(u, t)
        return (a * t[1] - b * u[1]) * e, (b * u[0] - a * t[0]) * e

    words = [[], [], []]
    for m in M:
        a = g * dot(m, u)
        rem = (abs(a) * pow(ell, -1, D) % D) * (1 if a >= 0 else -1)
        if ell * abs(rem) > abs(a):
            return None
        h = (a - ell * rem) // D
        for word, x in zip(words, (h, (g * dot(m, v) - Q * rem) // D, rem)):
            word.append(x)
    return [
        (d, w)
        for d, w in zip([back(D, -q), back(0, 1), back(ell, (Q - ell * q) // D)], words)
        if any(w)
    ]


def analyze(M):
    """Return rho and sufficient proofs. None as threshold means the u test alone works."""
    rho, _, _ = optimum(M)
    if not rho:
        return rho, []
    N = normals(M)
    certs = []
    for u, v in permutations(N, 2):
        T = threshold(parity(M), u, v, rho * N[u])
        if T is None or T >= rho * N[v]:
            certs.append((u, v, T))
    assert certs
    return rho, certs


def diamond(M, rho, u, v):
    if abs(det(u, v)) != 2:
        return False
    N = normals(M)
    products = [dot(m, u) * dot(m, v) for m in M if dot(m, u) % 2]
    return (
        N[u] == N[v]
        and N[u] >= 4
        and N[u] % 2 == 0
        and rho * N[u] == 2
        and len(products) == 2
        and products[0] * products[1] < 0
    )


def rays(u, v):
    q, D, _ = frame(u, v)
    if D == 1:
        yield 1, 0
    for ell in range(1, D):
        if gcd(ell, D) == 1:
            Q = q * ell % D
            yield ell, Q
            yield ell, Q - D


def ray_cutoff(M, rho, u, v, T, ell, Q):
    """First odd g beyond the last failure for this fixed ray, or None."""
    D = abs(det(u, v))
    if T is None:
        return 1
    inv = pow(ell, -1, D)
    V = sum(abs(dot(m, v)) for m in M)
    step = T - rho * V
    if step < 0:
        raise ValueError("pair does not certify rho")
    last = 0
    for g in range(1, 2 * D, 2):
        # For this residue, the u feasibility threshold and v excess are monotone.
        terms = []
        minimum = 1
        for m in M:
            a = dot(m, u)
            if not a:
                continue
            r = (g * abs(a) * inv) % D
            minimum = max(minimum, (ell * r + abs(a) - 1) // abs(a))
            terms.append((dot(m, v), Q * r * (1 if a >= 0 else -1)))

        def works(h, minimum=minimum, terms=terms):
            return h >= minimum and h * step >= rho * sum(
                abs(h * b - z) + abs(z) - h * abs(b) for b, z in terms
            )

        if works(g):
            continue
        high = max(minimum, 1 + abs(Q) * (D - 1))
        if step:
            high = max(high, ceil(2 * rho * sum(abs(z) for _, z in terms) / step))
        if not works(high):
            return None
        lo, hi = 0, (high - g + 2 * D - 1) // (2 * D)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if works(g + 2 * D * mid):
                hi = mid
            else:
                lo = mid
        last = max(last, g + 2 * D * lo)
    return last + 2 if last else 1


def best_split(M, rho, certs):
    choices = []
    for u, v, T in certs:
        for ell, Q in rays(u, v):
            b = ray_cutoff(M, rho, u, v, T, ell, Q)
            if b:
                choices.append((b, u, v, T, ell, Q))
                if b == 1:
                    return choices[-1]
    return min(choices) if choices else None


def rectangle(M):
    """Try all basis changes whose two rows each vanish on a column."""
    for u, v in permutations(normals(M), 2):
        if abs(det(u, v)) != 1:
            continue
        cols = [(dot(u, m), dot(v, m)) for m in M]
        p = [abs(x) for x, y in cols if x and not y]
        q = [abs(y) for x, y in cols if y and not x]
        rest = [(abs(x), abs(y), x * y) for x, y in cols if x * y]
        if len(p) == len(q) == 1 and len(rest) == 2 and len(M) == 4:
            a, b, c = rest[0]
            d, e, f = rest[1]
            if p[0] % 2 and q[0] % 2 and a == d and b == e and c * f < 0:
                return u, v
    return None


def tight_walk(M, rho):
    """Search the dual norm ball for an odd walk that matches the character."""
    if not rho or rho.numerator != 1 or rho.denominator % 2 == 0:
        return None
    k = rho.denominator
    a, b = max(combinations(M, 2), key=lambda ab: abs(det(*ab)))
    D = det(a, b)
    for i in range(k + 1):
        for j in range(i - k, k - i + 1):
            x, y = i * b[1] - j * a[1], j * a[0] - i * b[0]
            if x % D or y % D:
                continue
            u = x // D, y // D
            if sum(abs(dot(u, m)) for m in M) == k:
                return u
    return None
