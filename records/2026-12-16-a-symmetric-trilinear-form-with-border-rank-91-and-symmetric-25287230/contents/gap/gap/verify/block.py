"""Checks on one block and its restriction to eight coordinates."""

if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from itertools import permutations
from matrices import (P, arr, comb, coords, exterior, ft, inverse, kernel,
                      mon, mul_quadrics, multiply_linear, np, ordinary,
                      pairs_table, rank)
from data import local_table, mod


def block():
    x, w = map(mod, local_table())
    F = ((x.T*w % P) @ (x[:, :, None]*x[:, None, :] % P).reshape(18, -1))
    return x, w, F.reshape(9, 9, 9) % P


def minors(G):
    # All 3 by 3 minors of the restricted polar, as cubic polynomials.
    ids = np.array(exterior(8, 3))
    a, b, c = ids.T
    triples = mon(9, 3)
    U = np.zeros((len(a), len(a), len(triples)), dtype=np.int64)
    for t in permutations(range(3)):
        sign = (-1)**sum(t[i] > t[j] for i, j in exterior(3, 2))
        i, j, k = ids[:, t].T
        for q, triple in enumerate(triples):
            for l, m, n in set(permutations(triple)):
                U[:, :, q] += (sign * G[l, a[:, None], i[None, :]]
                               * G[m, b[:, None], j[None, :]]
                               * G[n, c[:, None], k[None, :]])
    assert rank(U.reshape(-1, len(triples))) == 165


def partial(G):
    # G is indexed by W, K, K. A takes M:K -> W to its alternating defect.
    A = np.zeros((8, 9, 8, 8, 8), dtype=np.int64)
    for i in range(8):
        A[i, :, i] = G
    a, b = np.array(exterior(8, 2)).T
    A = (A[:, :, a, b]-A[:, :, b, a]).reshape(72, -1) % P
    R = kernel(A)
    assert R.shape == (224, 153)
    X = np.zeros((153, 8, 8, 8), dtype=np.int64)
    X[:, a, b] = R.T.reshape(153, 28, 8)
    X[:, b, a] = -X[:, a, b]
    X = X.reshape(153, 8, 64) % P
    B, piv = coords(kernel(G.reshape(9, -1)).T)
    T = X[:, :, piv]
    assert B.shape == (55, 64) and not np.any((T@B-X) % P)
    B = B.reshape(55, 8, 8)
    assert rank(multiply_linear(B, 2)) == 960
    assert rank(multiply_linear(B, 3)) == 2640
    r = rank(multiply_linear(T, 2))
    assert r == 120*55-2640 == 3960
    print("Private centroids: 71, 960, 2640, 3960.", flush=True)


def private_variation(G):
    # M: K -> W maps to the polarization of G(Mh,h,h), times three.
    D = np.zeros((120, 8, 9), dtype=np.int64)
    for r, (i, j, k) in enumerate(mon(8, 3)):
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            D[r, a] += G[:, b, c]
    assert rank(D.reshape(120, 72)) == 72
    print("The private cubic variation has rank 72.", flush=True)


def checks_eight(x, w, F):
    G = F[:, :8, :8]
    assert rank(ordinary(G)) == 9
    minors(G)
    partial(G)
    private_variation(G)
    K = x[:, :8]
    assert np.all(K.any(axis=1)) and len(set(map(tuple, K))) == 18
    assert rank(ordinary(K[:, :, None]*K[:, None, :])) == 17
    I0 = kernel(ordinary(G)).T
    Ig = kernel(ordinary(G[:8])).T
    assert I0.shape == (27, 36) and Ig.shape == (28, 36)
    assert rank(mul_quadrics(I0, 8)) == 330-9
    assert rank(mul_quadrics(Ig, 8)) == 330-8
    print("Private quartic codimensions: 9 and 8. Row-square rank 17.", flush=True)


def linear_tests(I):
    # I has 37 columns in its dual. Compute the linear syzygies on I.
    d = len(I)
    triples = {a:i for i, a in enumerate(mon(9, 3))}
    C = np.zeros((9, d, len(triples)), dtype=np.int64)
    for t, pair in enumerate(mon(9, 2)):
        for j in range(9):
            C[j, :, triples[tuple(sorted((j,)+pair))]] = I[:, t]
    Z = kernel(C.reshape(9*d, -1).T)
    assert Z.shape == (333, 168)
    T = Z.T.reshape(168, 9, d)
    h = rank(multiply_linear(T, 1))
    assert h == 45*d - 495 - 1 == 1169


def projected(I):
    # Multiplication and tangent at v^2.
    M = mul_quadrics(I, 9)
    assert M.shape == (495, 703)
    L = kernel(M).T
    assert L.shape == (208, 703)
    L2 = I[:, -1]
    T = np.zeros((len(L), len(I)), dtype=np.int64)
    for i, (a, b) in enumerate(mon(len(I), 2)):
        T[:, a] += L[:, i]*L2[b]
        T[:, b] += L[:, i]*L2[a]
    assert rank(T) == 27
    # Degree-three consequences of the 208 relations.
    triples = {v:i for i, v in enumerate(mon(len(I), 3))}
    H = np.zeros((len(I), len(L), len(triples)), dtype=np.int16)
    for j in range(len(I)):
        sel = [triples[tuple(sorted(v+(j,)))] for v in mon(len(I), 2)]
        H[j][:, sel] = L
    assert H.shape == (37, 208, 9139)
    r = rank(H.reshape(-1, len(triples)))
    assert r == 9139-comb(14, 6)-28 == 6108
    print("Nine-coordinate projection: 495, 27, 6108. Cubic excess 28.", flush=True)


def probes(I, F):
    # Explicit cubic functionals on the 37 coordinates. Test their
    # annihilation of every relation times a variable before using them.
    from itertools import product
    v = np.eye(9, dtype=np.int64)[-1]
    m = np.array([np.outer(v, v), F[-1]] +
                 [np.outer(v, row)+np.outer(row, v)
                  for row in np.eye(9, dtype=np.int64)[:8]])
    R = I @ ordinary(m).T % P
    assert rank(R) == 10
    idx = [(r, s, j) for r in range(4) for s in range(4-r)
           for j in range([1, 8, 9, 1][r])]
    X = np.zeros((10, 10, 10, len(idx)), dtype=np.int64)
    for t in product(range(10), repeat=3):
        b = [j-2 for j in t if j >= 2]
        start = idx.index((len(b), t.count(0), 0))
        if not b:
            X[t+(start,)] = 1
        if len(b) == 1:
            X[t+(start+b[0],)] = 1
        if len(b) == 2:
            X[t+(slice(start, start+9),)] = F[:, b[0], b[1]]
        if len(b) == 3:
            X[t+(start,)] = F[tuple(b)]
    # Each entry is a sum of <= 1000 products of four residues.
    Z = np.einsum("ia,jb,kc,abct->ijkt", R, R, R, X, optimize=True) % P
    i, j = np.array(mon(37, 2)).T
    L = kernel(mul_quadrics(I, 9)).T
    assert not np.any((L @ Z[i, j].reshape(len(i), -1)) % P)
    return R, Z


def obstructions(I, Z):
    # Express each product of a basis element by a complementary
    # quadratic in terms of a basis of 495 products from I.
    _, sel = coords(I)
    J = np.delete(np.eye(45, dtype=np.int64), sel, axis=0)
    X = pairs_table(np.vstack([I, J]), 9)
    i, j = np.array(mon(37, 2)).T
    _, piv = coords(X[:, i, j])
    B = X[:, i[piv], j[piv]].T
    Y = X[:, :37, 37:].transpose(1, 2, 0).reshape(37*8, 495)
    A = Y @ inverse(B) % P
    assert np.array_equal(A @ B % P, Y)
    # q_a T(b,u)-q_b T(a,u), evaluated on each cubic probe.
    E = (A @ Z[i[piv], j[piv]].reshape(495, -1) % P)
    E = E.reshape(37, 8, 37, -1).transpose(2, 0, 1, 3)
    D = (E - E.swapaxes(0, 1)) % P
    _, piv = coords(D.reshape(-1, D.shape[-1]))
    assert len(piv) == 28
    return D[:, :, :, piv]


def wedge(D, R):
    # Determine all tensors in (dual of I) times the obstruction
    # space for which the exterior product is zero in each component.
    a, b, c = np.array(exterior(37, 3)).T
    K = np.eye(37*28, dtype=np.int64)
    for j in range(8):
        L = K.reshape(37, 28, -1)
        H = np.zeros((len(a), K.shape[1]), dtype=np.int64)
        # Chunk to bound memory use.
        for u, v, w in [(a, b, c), (b, c, a), (c, a, b)]:
            for pos in range(0, len(a), 128):
                r = slice(pos, pos+128)
                H[r] += np.einsum('ij,ijk->ik', D[v[r], w[r], j], L[u[r]])
        K = K @ kernel(H % P) % P
    assert K.shape == (1036, 47)
    # Every first component is in the ten-space R.
    B = kernel(R.T)
    assert not np.any((B.T @ K.reshape(37, -1)) % P)
    print("Cubic obstruction rank 28. Exterior kernel 47, with zero projection.",
          flush=True)


def check():
    x, w, F = block()
    checks_eight(x, w, F)
    I = kernel(ordinary(F[:8])).T
    assert I.shape == (37, 45)
    linear_tests(I)
    projected(I)
    R, Z = probes(I, F)
    wedge(obstructions(I, Z), R)


if __name__ == "__main__":
    check()
