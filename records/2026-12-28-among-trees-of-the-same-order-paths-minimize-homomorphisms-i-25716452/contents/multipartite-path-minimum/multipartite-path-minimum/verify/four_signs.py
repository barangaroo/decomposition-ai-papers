"""Exact polynomial checks on ordered weights, initialized at lightest weight 1."""

import sys
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from flint import fmpz_mpoly_ctx

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")
field = fmpz_mpoly_ctx.get(("x", "y", "z"))
x, y, z = field.gens()
one = field.constant(1)
zero = field.constant(0)
t = one
a, b, c = one + x, one + x + y, one + x + y + z
u = a, b, c
B = a + b + c
e2 = a * b + a * c + b * c
e3 = a * b * c
s2 = e2 + t * B
s3 = e3 + t * e2
s4 = t * e3
lengths = range(1, 4)
rows = range(3)


def add(U, V):
    return tuple(i + j for i, j in zip(U, V))


def sub(U, V):
    return tuple(i - j for i, j in zip(U, V))


def scale(d, U):
    return tuple(d * i for i in U)


def prod(U, V):
    """Identify roots, reducing z^3 by the characteristic polynomial of A."""
    h, p, q, r = U
    g, l, m, n = V
    u3 = q * n + r * m
    u4 = r * n
    return (
        h * g,
        p * l + 2 * e3 * u3,
        p * m + q * l + e2 * u3 + 2 * e3 * u4,
        p * n + q * m + r * l + e2 * u4,
    )


def E(U):
    _, p, q, r = U
    return p * B + q * (2 * e2) + r * (e2 * B + 3 * e3)


def push(U):
    h, p, q, r = U
    return E(U), t * h + 2 * e3 * r, p + e2 * r, q


def pair(U, V):
    return t * U[0] * V[0] + E(prod(U, V))


def edge(U, V):
    return pair(push(U), V)


h0 = (one, zero, zero, zero)
mono = [(zero, one, zero, zero), (zero, zero, one, zero), (zero, zero, zero, one)]
V = [add(h0, mono[0])]
for _ in range(16):
    V.append(push(V[-1]))
S = [one] + [pair(V[0], X) for X in V]
for j in range(4, 14):
    assert V[j] == add(
        add(scale(s2, V[j - 2]), scale(2 * s3, V[j - 3])), scale(3 * s4, V[j - 4])
    )
P = [B * S[l] - S[l + 1] for l in range(12)]
W = P[1]
tn = W * S[2] - B * P[2]
td = P[2]
M = list(map(E, mono))
q = [B * E(U) - pair(V[1], U) for U in mono]
assert q[0] == W


@cache
def arms(*tup):
    if not tup:
        return V[0]
    return prod(V[tup[0]], arms(*tup[1:]))


@cache
def D(i, j):
    return sub(arms(i, j), V[i + j])


def with_h(h, U):
    return (h,) + U[1:]


def high():
    yield h0
    for p, s in zip(mono, (one, b + c, (b + c) * a + 2 * b * c)):
        yield with_h(s, p)


def low():
    for p, m in zip(mono, M):
        yield p
        yield with_h(m, scale(B, p))


def other(j):
    yield h0
    for p in mono:
        yield with_h(tn * E(prod(V[j], p)), scale(t * B * td * V[j][0], p))


def folds(i, j, k):
    C = push(prod(D(i, j), V[k]))
    yield "slope", -C[0]
    for p, m in zip(mono, M):
        yield "block", pair(C, with_h(tn * m, scale(t * B * td, p)))


def init():
    yield "threshold", tn
    yield "threshold", td
    for l in range(1, 5):
        yield "path", P[l] * S[2] - S[l] * P[2]
    for i, j in combinations_with_replacement(lengths, 2):
        for k in lengths:
            for name, v in folds(i, j, k):
                yield name + str((i, j, k)), v


def two(i, j):
    """Projection and secant bounds for a two-arm vertex."""
    G = push(arms(i, j))
    H = G[0]
    C = [H * m - pair(G, p) for p, m in zip(mono, M)]
    n = i + j + 1
    F = push(D(i, j))
    d = -F[0]
    L = [d * m + pair(F, p) for p, m in zip(mono, M)]
    yield "mass", W * H - B * C[0]
    yield "beta", C[0]
    yield "d", d
    for k in (1, 2):
        Y = W * L[k] - L[0] * q[k]
        X = d * (W * C[k] - C[0] * q[k])
        yield "gamma", Y
        for l in range(1, 5):
            T = H * S[l] - S[l + n]
            Z = W * T - C[0] * P[l]
            if k == 1:
                yield "base", Z
            yield "slope", Y * T - X * S[l]
            yield "secant", d * Y * Z - X * (d * W * S[l] - L[0] * P[l])


def middle(i, j, A, Z, l, r):
    base = edge(prod(A, V[i]), prod(Z, V[j]))
    return l * (base - edge(prod(A, V[i + j]), Z)) + r * (
        base - edge(A, prod(Z, V[i + j]))
    )


def adj(i, j):
    if i == 1:
        l, r = one, zero
    elif j == 1:
        l, r = zero, one
    elif i == j:
        l, r = one, one
    elif i == 2:
        l, r = V[2][0], 2 * B * B
    else:
        l, r = 2 * B * B, V[2][0]
    for h, T in enumerate(high()):
        A = T
        for z, Z in enumerate(other(j)):
            yield "adj" + str((h, z)), middle(i, j, A, Z, l, r)


def turn(i, j, A, R, X):
    return edge(prod(A, V[j]), prod(R, push(X))) - edge(A, prod(R, push(prod(X, V[j]))))


def around(i, j):
    """Polarize the transfer test in the six generators of R."""
    C = push(D(i, j))
    rays = list(low())
    e = [pair(C, prod(R, push(h0))) for R in rays]
    for z in e:
        yield "pos", z
    for h, T in enumerate(high()):
        A = prod(V[i], T)
        g = [turn(i, j, A, R, h0) for R in rays]
        for v in g:
            yield "neg", -v
        for k, p in enumerate(mono):
            f = [turn(i, j, A, R, p) for R in rays]
            l = [pair(C, prod(R, push(p))) for R in rays]
            for s, u in combinations_with_replacement(range(len(rays)), 2):
                yield (
                    "move" + str((h, k, s, u)),
                    e[s] * f[u] + e[u] * f[s] - g[s] * l[u] - g[u] * l[s],
                )


def check(label, expr):
    if label.split("(")[0] in ("threshold", "mass", "d", "beta", "gamma"):
        assert expr, label
    if not expr:
        return (1, 0, 0)
    c = expr.coeffs()
    assert min(c) > 0, (label, "negative coefficient", min(c))
    return (1, len(c), int(expr.total_degree()))


EXPECTED = {
    "threshold": ({"block": 54, "path": 4, "slope": 18, "threshold": 2}, 1, "e55f34b48412346e"),
    "pairs": ({"base": 24, "beta": 6, "d": 6, "gamma": 12, "mass": 6, "secant": 48, "slope": 48}, 0,
              "70273056459335d3"),
    "adjacent": ({"adj": 144}, 20, "870d33c83e979933"),
    "transfer": ({"move": 2268, "neg": 216, "pos": 54}, 54, "9edf541037252cd6"),
}


def fingerprint(values):
    import hashlib
    return hashlib.sha256(repr(values).encode()).hexdigest()[:16]


def main(args):
    assert S[4](1, 1, 1) == 3546
    assert pair(V[0], arms(1, 1, 1))(1, 1, 1) == 3596
    if args == ["--base"]:
        print("Base (1,2,3,4). Path 3546, claw after component replacement 3596.")
        return
    if args == ["--mutate"]:
        for T, Z in product(high(), other(3)):
            # Interchange the coefficients of the two moves when i=2, j=3.
            check(
                "changed opposite-arm average",
                middle(2, 3, T, Z, 2 * B * B, V[2][0]),
            )
        raise RuntimeError("Mutation survived")
    vanish = args == ["--vanish"]
    if args and not vanish:
        raise ValueError(args)
    jobs = [
        ("threshold", init(), (78, 25909, 16)),
        (
            "pairs",
            (
                r
                for i, j in combinations_with_replacement(lengths, 2)
                for r in two(i, j)
            ),
            (150, 154628, 30),
        ),
        (
            "adjacent",
            (r for i, j in product(lengths, repeat=2) for r in adj(i, j)),
            (144, 71880, 20),
        ),
        (
            "transfer",
            (r for i, j in product(lengths, repeat=2) for r in around(i, j)),
            (2538, 2459643, 26),
        ),
    ]
    sections = []
    coverage = {}
    for name, entries, target in jobs:
        entries = list(entries)
        # Named coverage: number of tests per label, identically zero entries, and the value of every
        # tested polynomial at x=2, y=3, z=5, in order.
        labels = Counter(k.split("(")[0] for k, v in entries)
        zero = sum(1 for k, v in entries if not v)
        vals = [int(v(2, 3, 5)) if v else 0 for k, v in entries]
        coverage[name] = (dict(sorted(labels.items())), zero, fingerprint(vals))
        if name == "threshold":
            # -h_D > 0 in (5.4) is strict: every such entry must be a nonzero polynomial.
            if vanish:
                # Mutation for the stress test: make the first strict slope entry vanish.
                first = next(n for n, (k, v) in enumerate(entries) if k.split("(")[0] == "slope")
                entries[first] = (entries[first][0], entries[first][1] - entries[first][1])
            slopes = [v for k, v in entries if k.split("(")[0] == "slope"]
            assert len(slopes) == 18 and all(slopes), "strict slope test vanishes"
        row = [check(k, v) for k, v in entries]
        total = (
            sum(c for c, n, d in row),
            sum(n for c, n, d in row),
            max(d for c, n, d in row),
        )
        assert total == target, (name, total, target)
        print(name, total)
        sections.append(total)
    assert coverage == EXPECTED, coverage
    for name, (labels, zero, _) in coverage.items():
        print(name, "named tests", labels, "identically zero", zero)
    assert sum(v[0] for v in sections) == 2910
    assert sum(v[1] for v in sections) == 2712060
    print("All 2910 signs, 2712060 nonzero coefficients, every nonzero coefficient positive.")


if __name__ == "__main__":
    main(sys.argv[1:])
