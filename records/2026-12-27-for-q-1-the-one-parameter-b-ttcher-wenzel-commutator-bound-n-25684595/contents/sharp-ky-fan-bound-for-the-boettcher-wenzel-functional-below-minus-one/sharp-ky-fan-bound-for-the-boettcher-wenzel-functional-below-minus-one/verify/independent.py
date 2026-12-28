"""Second exact determinant derivation using Gram products and cofactor expansion.

Use this with witness_check.cpp. No imports from the first derivation (polynomial.py).
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import sys

from flint import fmpz_mpoly_ctx as ctx

R = ctx.get(("c", "h", "s", "t", "r", "p", "pbar", "e", "ebar"))
c, h, s, t, r, p, P, e, E = R.gens()
one = R.constant(1)
zero = R.constant(0)


def conj(f):
    return f.compose(c, h, s, t, r, P, p, E, e)


def dot(x, y):
    return sum(conj(a)*b for a, b in zip(x, y, strict=True))


def matrix():
    # Coordinates along u, a, x. Their metric has off-diagonal s.
    u = (one, zero, zero)
    a = (zero, one, zero)
    x = (zero, zero, one)
    v = (c, h, zero)

    def ip(y, z):
        return dot(y, (z[0], z[1]+s*z[2], z[2]+s*z[1]))

    def X(y):
        return -p*h*y[0]+p*c*y[1]+(p*c*s+e)*y[2]

    def apply(z):
        return ip(v, z), r*X(z)

    F = [u, u, x, x]
    g = [u, a, u, (zero, one, s)]
    P0 = [tuple(y-zz*ip(u, f) for y, zz in zip(f, u)) for f in g]

    # Start with blocks w²(theta D+G), wZ, theta w³ Z*, eta w² I.
    # Clear thirds by placing one extra factor 3 in each of the
    # first four columns (all six row positions).
    w = 1+t*(2-t)
    z = 2*t
    aw, bw = (1-t)**2*(w-2*t*t*r*r), (1-t)**2*(2*t*t-w*r*r)
    if "--mutate" in sys.argv:
        bw += one
    B = [[zero for j in range(6)] for i in range(6)]

    def cross(i, j):
        return ip(P0[i], x)*apply(F[j])[i//2]*r*conj(X(g[j]))

    for i in range(4):
        for j in range(4):
            d = ip(F[i], F[j])
            # (I-vv*) is an orthogonal projection for h²+c²=1.
            k = ip(g[j], g[i])-ip(g[j], v)*ip(v, g[i])
            # Write the coefficient with conjugate on i.
            val = aw*d*ip(g[i], g[j])
            val += w*w*d*(one if i < 2 else r*r)*ip(P0[i], P0[j])
            val += z*z*r*r*d*k
            val -= z*w*(cross(i, j)+conj(cross(j, i)))
            val += z*w*3*r*r*(1-s*s)*int(i == j and i % 2)
            B[i][j] = 3*val+z*w*dot(apply(F[i]), apply(F[j]))*(k-X(g[i])*conj(X(g[j])))
        for j, y in enumerate((u, x)):
            B[i][j+4] = w*apply(y)[i//2]*ip(u, g[i])-z*ip(F[i], y)*ip(v, g[i])
            B[j+4][i] = 3*aw*conj(B[i][j+4])
    B[4][4] = B[5][5] = bw
    # Diagonal similarity by h on entries 1,2,5. It removes odd h powers.
    J = [0, 1, 1, 0, 0, 1]
    for i in range(6):
        for j in range(6):
            final = zero
            for key, coeff in B[i][j].terms():
                ih = int(key[1])+J[i]-J[j]
                assert ih >= 0 and ih % 2 == 0
                exp = list(map(int, key))
                exp[1] = 0
                final += R.from_dict({tuple(exp): coeff})*(1-c*c)**(ih//2)
            B[i][j] = final
    return B


def det3(M, rows, columns):
    a, b, c1 = rows
    i, j, k = columns
    return (M[a][i]*(M[b][j]*M[c1][k]-M[b][k]*M[c1][j])
            + M[a][j]*(M[b][k]*M[c1][i]-M[b][i]*M[c1][k])
            + M[a][k]*(M[b][i]*M[c1][j]-M[b][j]*M[c1][i]))


def derive():
    M = matrix()
    total = zero
    for cols in combinations(range(6), 3):
        rest = sorted(set(range(6))-set(cols))
        sign = (-1)**(3+sum(cols))
        total += sign*det3(M, (0, 1, 2), cols)*det3(M, (3, 4, 5), rest)
    w = 2-(1-t)**2
    poly, rem = divmod(total, 6*((1-t)*w)**4)
    assert rem == 0
    d = r*p*(1+t)**2-t*c*c*(1+r*p)**2
    lhs = poly.subs({"e": 0, "ebar": 0, "s": 1})
    rhs = 216*((1+r*r)*(w-2*t*t*r*r)*(1-t)**2)**2*d*conj(d)
    # Restriction to |p|=1 as a Laurent polynomial.
    check = defaultdict(int)
    for (i, j, k, m, n, u, v, q, Q), z in (lhs-rhs).terms():
        assert j == k == q == Q == 0
        check[i, m, n, u-v] += int(z)
    assert not any(check.values())
    # Combined contributions of both members of each conjugate pair.
    out = defaultdict(int)
    for (i, j, k, m, n, u, v, q, Q), z in poly.terms():
        assert j == 0 and m+n >= 2
        assert poly[(i, j, k, m, n, v, u, Q, q)] == z
        x1, x2 = max((u-v, q-Q), (v-u, Q-q))
        out[m+n-2, i, n, x1, x2, q+Q, k, u+v] += int(z)
    assert all(out.values()) and len(out) == 47438
    return out


if __name__ == "__main__":
    terms = derive()
    if len(sys.argv) > 1:
        with Path(sys.argv[1]).open("x") as f:
            for key, z in sorted(terms.items()):
                print(*key, z, file=f)
    print("Independent expansion, conjugation and boundary checks passed.", len(terms), "terms")
