"""The tangent test on the four-dimensional core."""

if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from itertools import product
from flint import nmod_poly
from matrices import P, coords, exterior, ft, inverse, mon, np, rank
from shared import base, compound, curve, skewcolumns, skewpart


def wedge(l):
    pairs = exterior(4, 2)
    W = np.zeros((4, 6), dtype=np.int64)
    for a, (i, j, k) in enumerate(exterior(4, 3)):
        W[a, pairs.index((j, k))] = l[i]
        W[a, pairs.index((i, k))] = -l[j]
        W[a, pairs.index((i, j))] = l[k]
    return W


def columns(Ai, v, S):
    B = skewcolumns(Ai, v)
    # Each row is represented by six linear polynomials and one cubic.
    L = np.empty((24, 6, 4), dtype=np.int64)
    C = np.zeros((24, 20), dtype=np.int64)
    triples = mon(4, 3)
    for i in range(4):
        W = wedge(S[i])
        L[:, :, i] = (W @ B % P).reshape(6, 24).T
        for j, k in product(range(4), repeat=2):
            p = np.zeros((5, 4), dtype=np.int64)
            p[:4] = np.outer(S[j], S[k]) % P
            C[:, triples.index(tuple(sorted((i, j, k))))] += (
                W @ compound(skewpart(Ai, v, p))).ravel() % P
    C %= P
    _, independent = coords(np.hstack([L.reshape(24, -1), C]).T)
    assert len(independent) == 14
    return L[independent], C[independent]


def multiply(U, d, V, e):
    loc = {t:i for i, t in enumerate(mon(4, d+e))}
    out = np.zeros((len(U), len(loc)), dtype=np.int64)
    for k, t in enumerate(mon(4, e)):
        ix = [loc[tuple(sorted(s+t))] for s in mon(4, d)]
        out[:, ix] += U*V[:, k:k+1]
    return out % P


def minors(L, C):
    # Laplace expansion of all minors on the first 1,...,7 columns.
    H = np.ones((1, 1), dtype=np.int64)
    for j in range(7):
        V = L[:, j] if j < 6 else C
        old = {t:i for i, t in enumerate(exterior(len(L), j))}
        new = exterior(len(L), j+1)
        T = 0
        for k in range(j+1):
            rows = [old[t[:k]+t[k+1:]] for t in new]
            col = [t[k] for t in new]
            T += (-1)**(j-k)*multiply(H[rows], j, V[col], 1 if j < 6 else 3)
        H = T % P
    return H


def quadrics():
    q = [((0, 2), (1, 1)), ((0, 3), (1, 2)), ((1, 3), (2, 2))]
    loc = {t:i for i, t in enumerate(mon(4, 9))}
    data = []
    for f in mon(3, 3):
        for t in mon(4, 3):
            row = np.zeros(len(loc), dtype=np.int64)
            for u in product(range(2), repeat=3):
                a = t+sum((q[i][j] for i, j in zip(f, u)), ())
                row[loc[tuple(sorted(a))]] += (-1)**sum(u)
            data.append(row)
    return np.array(data) % P


def interpolate(M):
    n = len(M)
    V = np.array([[pow(t, j, P) for j in range(n)] for t in range(n)])
    return (inverse(V) @ M.reshape(n, -1) % P).reshape(M.shape)


def along(L, C, S):
    # The linear columns now have degree <=3, the last degree <=9.
    def value(t):
        x = np.array([1, t, t*t, t**3]) if t is not None else np.array([0, 0, 0, 1])
        l, g = curve(t, S)
        u = np.array([l[i]*g[j]-l[j]*g[i] for i, j in exterior(4, 2)]) % P
        last = C @ np.array([x[i]*x[j]*x[k] for i, j, k in mon(4, 3)]) % P
        H = L @ x % P
        assert not last.any() and not (H @ u % P).any() and u.any()
        return H

    # Two identities of degree <=9. Every 5 by 5 minor has degree <=15.
    M = np.array([value(t) for t in range(16)])
    assert rank(value(None)) == 5
    g = nmod_poly([], P)
    for i, J in enumerate(M):
        a, b = np.roll(np.arange(len(J)), i), np.roll(np.arange(6), i)
        rows = a[coords(J[a].T)[1]]
        cols = b[coords(J[rows][:, b])[1]]
        assert len(rows) == len(cols) == 5
        det = np.array([int(ft(R[rows][:, cols]).det()) for R in M], dtype=np.int64)
        g = g.gcd(nmod_poly(interpolate(det).tolist(), P))
        if g.degree() == 0:
            break
    assert g == nmod_poly([1], P)


def check():
    Ai, v, _, _, _, S = base()
    L, C = columns(Ai, v, S)
    H = minors(L, C)
    R = quadrics()
    assert H.shape == (3432, 220)
    assert rank(H) == rank(R) == rank(np.vstack([H, R])) == 92
    along(L, C, S)
    print("Tangent minors: span 92. The skew rank is five on the whole curve.",
          flush=True)


if __name__ == "__main__":
    check()
