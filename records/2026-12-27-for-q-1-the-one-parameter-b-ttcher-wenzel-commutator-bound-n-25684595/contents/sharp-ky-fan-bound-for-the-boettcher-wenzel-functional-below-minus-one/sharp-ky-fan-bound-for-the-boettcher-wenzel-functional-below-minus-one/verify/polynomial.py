"""Exact expansion of the compression determinant. No stored coefficients as input."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from collections import defaultdict
from pathlib import Path
import sys

from flint import fmpz_mpoly_ctx

ring = fmpz_mpoly_ctx.get(("t", "c", "h", "r", "p", "P", "e", "E", "s"))
t, c, h, r, p, P, e, E, s = ring.gens()


def pencil():
    w = 1+2*t-t*t
    a = (1-t)**2*(w-2*t*t*r*r)
    b = (1-t)**2*(2*t*t-w*r*r)
    U, N = 1-s*s, 1+3*s*s
    l = 1+s*s
    V = [c, h, c, h*l]
    R = [1, 1, 1, N]
    J = [[1, 0, 1, 0], [0, 1, 0, l], [1, 0, 1, 0], [0, l, 0, N]]
    Q = [[J[i][j]-V[i]*V[j] for j in range(4)] for i in range(4)]

    def build(z, y):
        T = [[c, h*s], [-h*r*z, r*(c*s*z+y)]]
        X = [-h*z, c*z, -h*z, c*l*z+s*y]
        M = [[T[i//2][j//2]*(i % 2)*(1+i//2) for j in range(4)] for i in range(4)]
        Z = [[w*T[i//2][j]*(1-i % 2)-2*t*V[i]*int(i//2 == j) for j in range(2)] for i in range(4)]
        return T, X, M, Z

    T, X, M, Z = build(p, e)
    Tb, Xb, Mb, Zb = build(P, E)

    def entry(i, j):
        d = int(i == j)
        z = a*R[i]*d+w*w*(1 if i == 1 else r*r*N)*d*(i % 2)
        z += 4*t*t*r*r*Q[i][j]*int(i//2 == j//2)
        z -= 2*t*w*s*r*(M[i][j]*Xb[j]+Mb[j][i]*X[i])
        z += 6*t*w*r*r*U*d*(i % 2)
        last = sum(Tb[k][i//2]*T[k][j//2] for k in range(2))
        return 3*z+2*t*w*last*(Q[i][j]-X[i]*Xb[j])

    H = [[entry(i, j) for j in range(4)] for i in range(4)]
    if "--mutate" in sys.argv:
        H[3][3] -= w*w
    return ([H[i]+[f*3 for f in Z[i]] for i in range(4)]
            + [[Zb[i][j]*a for i in range(4)]+[b*int(i == j) for i in range(2)] for j in range(2)])


def det(mat):
    sums = {0: ring.constant(1)}
    for row in mat:
        nxt = defaultdict(int)
        for mask, value in sums.items():
            for j, a in enumerate(row):
                if (mask >> j) & 1 or not a:
                    continue
                sign = (-1)**((mask >> j).bit_count())
                nxt[mask | (1 << j)] += sign*a*value
        sums = nxt
    return sums[63]


def reduced():
    det6 = det(pencil())
    assert all(m[2] % 2 == 0 for m in det6.monoms())
    det6 = det6.deflate([1, 1, 2]+[1]*6).compose(t, c, 1-c*c, r, p, P, e, E, s)
    out, rem = divmod(det6, 6*(1+2*t-t*t)**4*(1-t)**4)
    assert not rem and len(out) == 79815

    def factor(z):
        return r*z*(1+t)**2-t*c*c*(1+r*z)**2

    boundary = 216*(1+r*r)**2*(2*t*t*r*r+t*t-2*t-1)**2*(t-1)**4*factor(p)*factor(P)
    assert not (out.subs({"s": 1, "e": 0, "E": 0})-boundary) % (p*P-1)
    return out


def pack(poly):
    # p=m*u, e=sqrt((1-s²)(1-m²))*v. Write v in polar form.
    coeff = defaultdict(int)
    for degrees, a in poly.terms():
        i, j, hh, k, l, L, n, N, g = map(int, degrees)
        assert hh == 0 and i+k >= 2
        coeff[i+k-2, j, k, l-L, n-N, n+N, g, l+L] += int(a)
    terms = {}
    for key, a in coeff.items():
        it, ic, ir, x, y, d, is_, im = key
        assert coeff[it, ic, ir, -x, -y, d, is_, im] == a
        if (x, y) < (0, 0):
            continue
        assert is_+d <= 12 and im+d <= 8
        assert it <= 22 and ic <= 10 and ir <= 12
        assert abs(x) <= 4 and abs(y) <= 3 and d <= 6
        assert ic+2*ir <= 32 and ic+ir <= 20
        terms[key] = a*(1 if (x, y) == (0, 0) else 2)
    assert len(terms) == 47438
    return terms


if __name__ == "__main__":
    values = pack(reduced())
    with Path(sys.argv[1]).open("x") as f:
        for key in sorted(values):
            print(*key, values[key], file=f)
    print("Boundary identity and determinant expansion checked.", len(values), "terms")
