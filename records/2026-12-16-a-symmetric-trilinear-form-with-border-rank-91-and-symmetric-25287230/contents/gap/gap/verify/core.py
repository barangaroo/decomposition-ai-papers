"""Cubic and skew tests, including the case of a square on the core alone."""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from matrices import P, exterior, kernel, mon, np, ordinary, rank, reduce_rows
from shared import HALF, base, compound, curve, skewcolumns, skewpart, square


def gradient(A):
    n = len(A)
    target = {v:i for i, v in enumerate(mon(n, n+1))}
    H = np.zeros((n, len(mon(n, n-1)), len(target)), dtype=np.int64)
    for i, t in enumerate(mon(n, n-1)):
        for a, b in np.ndindex((n, n)):
            H[:, i, target[tuple(sorted(t+(a, b)))]] += A[:, a, b]
    assert rank(H.reshape(-1, len(target))) == len(target)


def canonical(Ai, v):
    n = v.shape[-1]
    gradient(Ai[:n])
    for e in np.eye(n, dtype=np.int64):
        s = v @ e % P
        p = Ai @ e * HALF % P
        T = sum(c*square(A) for c, A in zip(s, Ai))-skewpart(Ai, v, p)
        assert not compound(T).any()
    B = skewcolumns(Ai, v)
    assert rank(B.reshape(len(B), -1)) == n*(n-1)//2
    # Three local annihilators are independent in the full model.
    if n == 4:
        for i, j, k in exterior(n+1, 3):
            M = [np.outer(v[a], v[a]) for a in (i, j, k)]+[Ai[i]-Ai[k], Ai[j]-Ai[k]]
            assert rank(ordinary(np.array(M))) == 5
    return B


def mixed_tensor(B):
    # The cubic identities expressing (2x2 minor of Q) times an entry
    # of Q as a linear combination of entries of Q tensor B.
    pairs = mon(4, 2)
    loc = np.array([[pairs.index(tuple(sorted((i, j)))) for j in range(4)]
                    for i in range(4)])
    triple = {t:i for i, t in enumerate(mon(10, 3))}
    R = np.zeros((6, 6, 10, 220+60), dtype=np.int64)
    for m, (i, j) in enumerate(exterior(4, 2)):
        for n, (k, l) in enumerate(exterior(4, 2)):
            for a in range(10):
                R[m, n, a, triple[tuple(sorted((a, loc[i, k], loc[j, l])))]] += 1
                R[m, n, a, triple[tuple(sorted((a, loc[i, l], loc[j, k])))]] -= 1
                R[m, n, a, 220+6*a:220+6*a+6] = -B[:, m, n]
    Z = kernel(R.reshape(-1, 280))
    # Project to the last 60 coordinates and take a basis.
    T = reduce_rows(Z[220:].T).T
    assert T.shape == (60, 14)
    L = T.reshape(10, 6, 14)

    def minor(a, b, c, d):
        x = np.outer(a, d)-np.outer(b, c)
        i, j = np.array(mon(14, 2)).T
        return (x[i, j]+(i != j)*x[j, i]) % P

    H = np.array([minor(L[i, k], L[i, l], L[j, k], L[j, l])
                  for i, j in exterior(10, 2) for k, l in exterior(6, 2)])
    Z2 = kernel(H)
    assert Z2.shape == (105, 21)
    # Each of the six columns, restored to a symmetric matrix, has rank <= 1.
    D = L[loc]
    for a in range(6):
        for i, j in exterior(4, 2):
            for k, l in exterior(4, 2):
                q = minor(D[i, k, a], D[i, l, a], D[j, k, a], D[j, l, a])
                assert not (q @ Z2 % P).any()


def original(Ai, v, s0, y, S):
    L = curve(None, S)[0]
    s = s0[:4]
    assert np.array_equal(v @ s % P, s0)
    assert (L @ s) % P == 1
    p = ((Ai[:4] @ s-3*np.outer(L, L))*HALF) % P
    assert np.array_equal((y[:4]-y[4]) % P, p)
    assert not (p @ s % P).any()


def check():
    Ai, v, _, s0, y, S = base()
    B = canonical(Ai, v)
    original(Ai, v, s0, y, S)
    for i in range(5):
        canonical(*base(i))
    print("Smoothness and canonical identities on all six cores. Triple ranks 5.",
          flush=True)
    mixed_tensor(B)
    print("Core-only normal: mixed space dimension 14, quadratic nullity 21.",
          flush=True)


if __name__ == "__main__":
    check()
