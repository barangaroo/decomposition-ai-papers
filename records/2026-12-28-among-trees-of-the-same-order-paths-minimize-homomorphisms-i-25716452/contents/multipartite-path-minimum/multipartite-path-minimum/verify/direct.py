"""Independent reconstruction via path sums and unreduced polynomials.
Run with --flint for python-flint integer polynomials (as in the archived replay); without it SageMath is used.
No imports from the first program.
"""

import sys
from functools import cache
from itertools import combinations_with_replacement, product
from time import monotonic

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def counts(weights, length):
    v = [1] * len(weights)
    a = [1]
    for n in range(length):
        y = [w * x for w, x in zip(weights, v)]
        a.append(sum(y))
        v = [a[-1] - x for x in y]
    return a


def build(weights):
    # Minimum normalized to one
    r = len(weights)
    q = r - 1
    assert weights[0] == 1
    ordinary = weights[1:]
    B = sum(ordinary)
    full = counts(weights, 4 * r + 2)
    L = counts(ordinary, 4 * r + 2)
    E = range(q)
    I = range(1, r)
    H = [1]
    P = [(1,)]
    endpoint = [1]
    for k in range(1, 2 * r + 1):
        H.append(full[k] - H[-1])
        P.append((H[-2],) + P[-1])
        endpoint.append(L[k] - ordinary[0] * endpoint[-1])

    @cache
    def moment(k, *factors):
        if not factors:
            return L[k + 1]
        if len(factors) > 1 and factors != tuple(sorted(factors)):
            return moment(k, *sorted(factors))
        if factors[0] == 0:
            return moment(k, *factors[1:])
        i = factors[0]
        return H[i - 1] * moment(k, *factors[1:]) + moment(k + 1, i - 1, *factors[1:])

    for i in I:
        assert full[i + 1] == H[i] + sum(p * L[k + 1] for k, p in enumerate(P[i]))
    gap = [B * full[l] - full[l + 1] for l in range(1, r + 1)]
    W = gap[0]
    threshold = full[2] * W - B * gap[1]

    def base():
        for strict in (threshold, gap[1]):  # N and Gamma_2 are strict tests
            assert strict, "strict threshold test vanishes"
            yield strict
        for v, x in zip(gap, full[1:]):
            yield full[2] * v - x * gap[1]

    def triple(i, j):
        for k in I:
            h = H[k] * (H[i] * H[j] - H[i + j])

            def val(l):
                return moment(l, i, j, k) - moment(l, i + j, k)

            strict = -val(0)  # -h_D is a strict test
            assert strict, "strict triple test vanishes"
            yield strict
            for n in E:
                yield B * gap[1] * (val(n + 1) + h * L[n + 1]) + threshold * L[
                    n + 1
                ] * val(0)

    def pair(i, j):
        m = 1 + i + j
        old = moment(0, i, j)
        d = H[m] - old

        def cost(n):
            return H[i] * H[j] * L[n + 1] + moment(n + 1, i, j)

        def boundary(n):
            # Choose the exterior scalar so that merging does not change the count.
            C = old * L[n + 1] - cost(n)
            mass = d * L[n + 1] + cost(n) - moment(n, m)
            p = B * L[n + 1] - moment(n, 1)
            return p, C, mass

        k, c, z = boundary(0)
        assert k == W
        yield W * old - B * c
        yield c
        assert d
        yield d
        short = bool(i % 2 or j % 2)
        R = [full[l] * old - full[l + m] for l in range(1, r + 1)]
        if short:
            yield z * gap[1] - W * d * full[2]
        else:
            for a, b in zip(R, gap):
                yield W * a - c * b
        for n in range(1, q):
            p, u, v = boundary(n)
            area = k * v - z * p
            assert area
            yield area
            yield R[1] * area - d * full[2] * (k * u - c * p)
            if not short:
                for g, a, s in zip(gap, R, full[1:]):
                    # Signed determinant with rows (W,z,c), (p,v,u), (g,d*s,a).
                    yield (
                        k * (v * a - u * d * s)
                        - z * (p * a - u * g)
                        + c * (p * d * s - v * g)
                    )

    @cache
    def weights_for(i, j):
        if i > j:
            return weights_for(j, i)[::-1]
        if i == 1:
            return (1, 0)
        if i == j:
            return (1, 1)
        if (i, j) == (2, 4):
            return 1, 2
        if (i, j) == (3, 5):
            return 1, 1
        if (i, j) == (2, 3):
            return H[2], 2 * B**2
        if (i, j) == (4, 5):
            return (2 + ordinary[0] + ordinary[-2]) * H[2], (1 + ordinary[-2]) * B**2
        if (i, j) == (2, 5):
            return 2 * H[2], 2 * B**2
        if (i, j) == (3, 4):
            return 2 * B**2, 2 * H[2]
        raise ValueError(i, j)

    def opposite(i, j, mutate=False):
        p, b = weights_for(i, j)
        if mutate and (i, j) == (2, 3):
            p, b = b, p

        def value(u, v):
            # At the left endpoint, retain a unit monomial with its minimum scalar.
            # At right clear the denominator of the nonzero polynomial ray.
            f = B * gap[1] * H[j]
            left = [H[v] * moment(a, u) for a in E]
            right = [f * H[u] * moment(c, v) for c in E]
            middle = [f * moment(l + 1, u, v) for l in range(2 * q - 1)]
            # Both scalars nonzero, both polynomial components empty
            yield 0
            yield from left
            yield from right
            for a, c in product(E, repeat=2):
                yield (
                    left[a] * threshold * moment(c, j)
                    + right[c] * endpoint[a]
                    + middle[a + c]
                )

        for old, x, y in zip(value(i, j), value(i + j, 0), value(0, i + j)):
            yield p * (old - x) + b * (old - y)

    return (
        ("basic", base),
        (
            "triple",
            lambda: (
                h for t in combinations_with_replacement(I, 2) for h in triple(*t)
            ),
        ),
        (
            "pair",
            lambda: (h for t in combinations_with_replacement(I, 2) for h in pair(*t)),
        ),
        (
            "adj",
            lambda: (
                h
                for t in product(I, repeat=2)
                for h in opposite(*t, mutate="--mutate" in sys.argv)
            ),
        ),
    )


TARGET = {
    5: ((7, 1054, 8), (200, 551946, 20), (157, 925165, 28), (400, 2004478, 25)),
    6: ((8, 4501, 9), (450, 9631995, 24), (267, 12430635, 30), (900, 46517624, 31)),
}


def main(size, backend):
    q = size - 1
    if backend == "flint":
        from flint import fmpz_mpoly_ctx

        R = fmpz_mpoly_ctx.get(tuple("abcdefgh"[:q]))
        w = [R.constant(1)]
    else:
        from sage.all import QQ, PolynomialRing

        R = PolynomialRing(QQ, names=tuple("abcdefgh"[:q]))
        w = [R.one()]
    for x in R.gens():
        w.append(w[-1] + x)
    start = monotonic()
    for (name, entries), target in zip(build(w), TARGET[size], strict=True):
        n = t = m = 0
        for h in entries():
            n += 1
            if not h:
                continue
            c = h.coeffs() if backend == "flint" else h.coefficients()
            assert min(c) > 0, (name, n, "negative term", min(c))
            if backend == "sage":
                assert all(v.denominator() == 1 for v in c)
            t += len(c)
            m = max(m, h.total_degree())
        assert (n, t, m) == target, (name, (n, t, m), target)
        print(size, name, n, t, m, flush=True)


if __name__ == "__main__":
    done = [int(x) for x in sys.argv[1:] if x.isdigit()] or [5, 6]
    for r in done:
        main(r, "flint" if "--flint" in sys.argv else "sage")
    print("Direct recomputation confirmed every table for", " and ".join(map(str, done)), "colours.")
