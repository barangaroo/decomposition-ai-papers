"""Integer polynomial proof for both variance recursions, before Bernstein expansion."""

from flint import fmpz_mpoly_ctx
from itertools import combinations_with_replacement

if not __debug__:
    raise SystemExit("Run without -O")
ctx = fmpz_mpoly_ctx.get("q u v A V rho ell m X W J Y T L".split())
q, u0, v0, A0, V0, rho, ell, m, X0, W0, J0, Y0, T0, L0 = ctx.gens()
one = 0 * q + 1
zero = 0 * q
a = 1 - q
S = 10**8


def indices(k):
    idx = []
    for i, j in combinations_with_replacement(range(4 - k), 2):
        n = (3 if i == j == 0 else 2) if k else 1
        idx.extend((i, j, r - s, s) for r in range(n + 1) for s in range(r + 1))
    return idx + [(2, 2, -1, 0)]


def cheb(x, y):
    """Numerators of T_i(x/y)."""
    return [one, x, 2 * x * x - y * y, 4 * x * x * x - 3 * x * y * y]


def residual(k, price, co, support, left, right):
    """Return homogeneous integer polynomials, all four inputs centred at P."""
    d = 1 - k
    idx = indices(k)
    assert len(co) == 4 * len(idx) and price > 0
    # r masses of input lists are units.
    u, v, X, W, J = (u0, v0, X0, W0, d * J0) if left else (one, one, zero, zero, zero)
    A, V, Y, T, L = (A0, V0, Y0, T0, d * L0) if right else (one, one, zero, zero, zero)
    if support:
        V, T, L = one, zero, zero
    assert left or support
    b = (1 - u) * v
    c = u * v
    e = 1 - v
    if support:
        i, j = one, rho * v
        H = G = i + j
    else:
        i, j = q, a * b
        G = i + j
        H = q + a * v
    I = G - j * A
    Z = H - G * V
    scale = (
        H**5 * (I if right else 1)
        if support
        else G**2 * H ** (3 + k) * (I * Z if right else 1)
    )

    # Evaluate four potentials at U=N/D, V=DF/H, with signals z_i/d_i.
    def pot(N, D, F, H, z, den, mul):
        y = D * F
        r = N * F
        t = H - y
        C = cheb(6 * r - H, H)
        B = cheb(2 * y - H, H)
        sig = {
            (0, 0): (one, one),
            (0, 1): (r, H),
            (0, 2): (y * t, H**2),
            (0, 3): (y, H),
            (1, 1): (r * (D - N), H * D),
            (1, 2): (r * t, H**2),
            (1, 3): (r, H),
            (2, 2): (y * t, H**2),
            (2, 3): (r * t, H**2),
            (3, 3): (y, H),
        }
        agg = [zero] * 4
        pre = {}
        for pos, (h, l, r1, r2) in enumerate(idx):
            if not z[h] or not z[l]:
                continue
            rnum, rden = sig[h, l]
            key = h, l, r1 + r2
            if key not in pre:
                base = mul * rnum * z[h] * z[l]
                div = rden * den[h] * den[l]
                if r1 < 0:
                    base *= N
                    div *= D
                else:
                    div *= H ** (r1 + r2)
                pre[key] = base / div
            val = pre[key]
            if r1 >= 0:
                val = val * C[r1] * B[r2]
            for o in range(4):
                agg[o] = agg[o] + val * co[len(idx) * o + pos]
        return agg

    def inp(u, v, X, W, J, flag):
        return pot(u, one, v, one, [m, X, W, J], [one] * 4, one) if flag else [zero] * 4

    hB, hC, hE, hP = inp(u, v, X, W, J, left)
    rate = (q * a if k else a**2) * price * m * m
    beta = q * (S + k * price) * m * m
    hR = hE + hP + e * beta - S * e * v * W**2
    # From this point the slacks have an extra factor 'scale'.
    w = scale / H
    if support:
        x = (k + (1 - 2 * k) * a * ell) * m + e * W
        jg = wg = zero
        B = w * (hR + k * ell * rate)
        C = w * rho * hP
        E = zero
        P = B + C - S * j * (w / H) * x * x
    else:
        x = k * m + e * W - u * X - J
        jg = -d * (j - q * e) * m - q * v * J
        wg = G * (d * m - X) + jg - q * x
        mb = J + u * X
        mg = G * mb + q * x - jg
        loss = b * (G * (mb + (q if k else a) * m) - mg) ** 2
        loss += q * c * (G * (mb - X + k * m) - mg) ** 2
        loss += q * e * (G * (W + (k - d) * m) - mg) ** 2
        B = w * q * hR
        C = w * a * hB
        E = w * a * hC
        P = w * (hB + q * (hC + hE) + k * b * rate) - S * (w / G**2) * loss
    if d:
        r = w * rate * ((ell + 1) if support else 1)
        B += i * r
        C += j * r
        E += (H - G) * r
        P += G * r
    if right:
        rB, rC, rE, rP = inp(A, V, Y, T, L, True)
        rR = rP + rE + (1 - V) * beta - S * V * (1 - V) * T**2
        B = (
            V * B
            + i * w * rP
            + V * (1 - A) * C
            + j * w * rB
            - S * (w / I) * V * i * j * (1 - A) * (x - L - A * Y) ** 2
        )
        C = A * V * C + j * w * rC
        if not support:
            E = (
                E
                + w * (H - G) * rR
                + (1 - V) * P
                + w * G * rE
                - S * (w / (Z * G)) * (H - G) * (1 - V) * (wg - V * G * T) ** 2
            )
        else:
            # This is the propagated potential in the E coordinate,
            # even when the underlying event has zero mass.
            E = scale * rE
        P = V * P + G * w * rP
        z = [
            m,
            i * (x - L) + G * (1 - A) * Y,
            (H - G) * wg + H * G * (1 - V) * T,
            jg + j * L,
        ]
        den = [one, I, G * Z, G]
    else:
        z = [m, x, wg, jg]
        den = [one, one, G, G]
    res = pot(j * A, G, V, H, z, den, scale)
    b1, c1, e1, p1 = [f - g for f, g in zip([B, C, E, P], res)]
    out = [
        p1 + q * e1,
        p1 + e1,
        b1 + q * (1 + a) * c1 + q * e1,
        b1 + c1 + q * e1,
        a * b1 + a * q * c1 + q * (e1 + p1),
    ]
    if support and not right:
        out.append(P)
    return out, scale
