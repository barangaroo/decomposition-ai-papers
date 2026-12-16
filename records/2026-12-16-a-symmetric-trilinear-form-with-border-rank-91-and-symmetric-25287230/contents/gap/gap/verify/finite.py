"""Elimination for a nonzero coefficient of the common relation.

Rows are polynomials. Columns of nullspaces are possible evaluation vectors,
in particular over any extension of the prime field. Only necessary affine
consequences are used.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from matrices import P, coords, kernel, mon, np, reduce_rows
from shared import base, compound, drift, quad_coeffs, skewpart, square

N = 25
ONE = N-1


def equations():
    Ai, v, kappa, *_ = base()
    F = np.array([square(A) for A in Ai])

    def value(x):
        h, u = x[ONE], x[4:8]
        p = np.vstack([x[8:ONE].reshape(4, 4), np.zeros(4, dtype=np.int64)])
        s = np.append(x[:4], (h-x[:4].sum()) % P)
        Q = (p[:4]+p[:4].T-np.einsum("i,ijk->jk", s, Ai)) % P
        # Modify D_C from lambda=0 to lambda=-Q.
        E = drift(Ai, v, kappa, s, p)+u[:, None, None]*Q
        T = (h*(np.einsum("i,ijklm->jklm", s, F)
                -skewpart(Ai, v, p))-square(Q)) % P
        return np.concatenate((p[:4] @ s[:4]-u*h, E.ravel(), compound(T).ravel())) % P

    return reduce_rows(quad_coeffs(value, N))


def ordered(degree):
    # Graded order after h=1. Within a degree break ties lexicographically.
    return sorted(mon(N, degree), key=lambda t:(t.count(ONE), t))


def indices(dom, cod):
    where = {t:i for i, t in enumerate(cod)}
    return np.array([[where[tuple(sorted(t+(i,)))] for t in dom] for i in range(N)])


def cubics(M):
    x, y = mon(N, 2), ordered(3)
    H = np.zeros((N, len(M), len(y)), dtype=np.int64)
    for i, cols in enumerate(indices(x, y)):
        H[i][:, cols] = M
    R, piv = coords(H.reshape(-1, len(y)))
    free = np.setdiff1d(np.arange(len(y)), piv)
    Z = np.zeros((len(y), len(free)), dtype=np.int64)
    Z[piv] = -R[:, free] % P
    Z[free] = np.eye(len(free), dtype=np.int64)
    return Z, piv, free


def quartics(Z, piv, free):
    """Reduce each multiple by one available cubic pivot, then enforce
    compatibility with ALL the cubic pivots times ALL variables.
    """
    a, b = ordered(3), ordered(4)
    ix = indices(a, b)
    choices = [[] for _ in b]
    for i in range(N):
        for j in piv:
            choices[ix[i, j]].append((i, j))
    basis = [i for i, op in enumerate(choices) if not op]
    R = np.zeros((len(b), len(basis)), dtype=np.int64)
    R[basis] = np.eye(len(basis), dtype=np.int64)
    nz = [np.flatnonzero(row) for row in Z]
    for k in range(len(b)-1, -1, -1):
        if not choices[k]:
            continue
        i, j = min(choices[k], key=lambda pair:len(nz[pair[1]]))
        mask = nz[j]
        cols = ix[i, free[mask]]
        assert not len(cols) or cols.min() > k
        R[k] = Z[j, mask] @ R[cols] % P
    K = np.eye(len(basis), dtype=np.int64)
    for i in range(N):
        L = R[ix[i]] @ K % P
        K = K @ kernel((L[piv]-Z[piv] @ L[free]) % P) % P
        assert K.shape[1] > 0
    return R @ K % P


def down(Z, d):
    loc = {t:i for i, t in enumerate(ordered(d))}
    H = Z[[loc[t+(ONE,)*(d-2)] for t in mon(N, 2)]]
    return kernel(H.T).T


def force(U):
    """Check (s_i^2-s_i*h)^2 for each i in {1,...,5}."""
    loc = {t:i for i, t in enumerate(ordered(4))}
    for x in [[(j, 1)] for j in range(4)]+[[(ONE, 1)]+[(j, -1) for j in range(4)]]:
        y = [(i, j, c*d) for i, c in x for j, d in x]+[(i, ONE, -c) for i, c in x]
        val = sum(a*b*U[loc[tuple(sorted((i, j, k, l)))]]
                  for i, j, a in y for k, l, b in y)
        assert not (val % P).any()


def check():
    M = equations()
    assert M.shape == (64, 325)
    for n in [111, 139, 140, 145]:
        M = down(cubics(M)[0], 3)
        assert M.shape == (n, 325)
        print("Cubic step, retained", n, flush=True)
    for n in [207, 260, 260]:
        U = quartics(*cubics(M))
        M = down(U, 4)
        assert M.shape == (n, 325)
        print("Quartic step, retained", n, flush=True)
    assert U.shape == (20475, 80)
    force(U)
    print("All five squared idempotence equations follow.", flush=True)


if __name__ == "__main__":
    check()
