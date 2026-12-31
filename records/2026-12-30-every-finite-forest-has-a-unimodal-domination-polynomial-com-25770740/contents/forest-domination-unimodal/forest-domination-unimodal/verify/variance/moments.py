"""Independent derivation through products of weighted raw moments."""

from flint import fmpz_mpoly_ctx
import itertools

if not __debug__:
    raise SystemExit("Run without -O")

C = fmpz_mpoly_ctx.get("q u v A V rho ell m X W J Y T L".split())
q, u, v, A, V, rho, ell, m, X, W, J, Y, T, L = C.gens()
a = 1 - q
unit = m * 0 + 1
zero = unit - 1
O = 10**8


def divide(x, y):
    assert y
    res, rem = divmod(x, y)
    assert not rem
    return res


# Tuples are (total weight, weighted score, scaled weighted budget less second raw moment).
def add(x, y):
    return tuple(i + j for i, j in zip(x, y))


def times(x, y):
    p, s, t = x
    r, h, z = y
    return p * r, s * r + h * p, t * r + z * p - 2 * O * s * h


def atom(weight, mean, slack):
    return weight, weight * mean * m, weight * (slack - O * mean**2) * m**2


def expand(k, amount, co, leaf, left, right):
    D = amount * 100000
    fee = (1 - k) * a * a * D
    credit = k * q * a * D

    def potential(b, c, e, signals, mult):
        p = b + c
        r = p + e

        def chebyshev(num):
            vals = [unit, num]
            for _ in (2, 3):
                vals.append(2 * num * vals[-1] - r * r * vals[-2])
            return vals

        masses = [
            (unit, unit),
            (c, r),
            (p * e, r * r),
            (p, r),
            (b * c, r * p),
            (c * e, r * r),
            (c, r),
            (p * e, r * r),
            (c * e, r * r),
            (p, r),
        ]
        f = chebyshev(6 * c - r)
        g = chebyshev(2 * p - r)
        pairs = list(itertools.combinations_with_replacement(range(4), 2))
        out = []
        extra = zero
        for (i, j), (num, den) in zip(pairs, masses):
            if k and j == 3:
                continue
            x, y = signals[i]
            z, t = signals[j]
            base = mult * num * x * z
            bot = den * y * t
            for deg in range(2 + (k if i + j else 2 * k)):
                w = divide(base, bot * r**deg)
                for h in range(deg + 1):
                    out.append(w * f[deg - h] * g[h])
            if i == j == 2:
                extra = divide(base * c, bot * p)
        out.append(extra)
        width = len(out)
        assert len(co) == 4 * width
        return [
            sum((z * c for z, c in zip(out, co[i : i + width])), zero)
            for i in range(0, len(co), width)
        ]

    def inp(t, s, x, w, j, exists):
        if not exists:
            a0 = atom(zero, zero, zero)
            a1 = atom(unit, zero, zero)
            return a0, a1, a0, a1, a1
        b, c, e = (1 - t) * s, t * s, 1 - s
        j = j * (1 - k)
        st = potential(b, c, e, [(r, unit) for r in [m, x, w, j]], unit)
        mus = [j + t * x, j - (1 - t) * x, w - (1 - k) * m, zero]
        B, C, E, P = [
            (p, p * z, h - O * p * z * z) for p, z, h in zip([b, c, e, s], mus, st)
        ]
        # Signed factor (1+x)y-x has mass 1, mean 1-k, and
        # scaled budget minus raw second moment (O+D)q or -Oa.
        signed = (unit, (1 - k) * m, ((O + D) * q if k else -O * a) * m * m)
        return B, C, E, P, add(P, times(signed, E))

    B, C, E, P, R = inp(u, v, X, W, J, left)
    if leaf:
        F = atom(unit, k + ell * (q if k else a), ell * credit + (ell + 1) * fee)
        G = atom(rho, k * ell, (ell + 1) * fee)
        B, C, E = times(R, F), times(P, G), atom(zero, zero, zero)
        P = add(B, C)
    else:
        sel = atom(q, k * unit, fee)
        off = atom(a, zero, fee)
        free = atom(unit, q if k else a, fee + credit)
        P = add(times(free, B), times(sel, add(C, E)))
        B, C, E = times(sel, R), times(off, B), times(off, C)
    pg = P[0]
    if right:
        rB, rC, rE, rP, rR = inp(
            A, unit if leaf else V, Y, zero if leaf else T, zero if leaf else L, True
        )
        B, C, E, P = (
            add(times(B, rP), times(C, rB)),
            times(C, rC),
            add(times(E, rR), times(P, rE)),
            times(P, rP),
        )
    b, c, e, p = (x[0] for x in (B, C, E, P))
    assert b + c == p
    r = p + e
    mult = r**5 if leaf else r ** (3 + k) * pg**2
    if right:
        mult *= b if leaf else divide(b, V) * e
    if k:
        assert B[1] + C[1] == P[1]
    signals = [
        (m, unit),
        (B[1] * c - C[1] * b, b * c),
        (E[1] * p - P[1] * e + (1 - k) * m * e * p, e * p) if e else (zero, unit),
        (B[1] + C[1] - P[1], p),
    ]

    def slack(rec):
        x, s, y = rec
        if not x:
            assert not s
            return divide(y * mult, r)
        return divide((y * x + O * s * s) * mult, x * r)

    vals = [slack(X) for X in (B, C, E, P)]
    delta = [s - h for s, h in zip(vals, potential(b, c, e, signals, mult))]
    result = []
    for mask in [
        (0, 0, q, 1),
        (0, 0, 1, 1),
        (1, 1 - a * a, q, 0),
        (1, 1, q, 0),
        (a, a * q, q, q),
    ]:
        result.append(sum((x * c for x, c in zip(delta, mask)), zero))
    if leaf and not right:
        result.append(vals[-1])
    return result, mult
