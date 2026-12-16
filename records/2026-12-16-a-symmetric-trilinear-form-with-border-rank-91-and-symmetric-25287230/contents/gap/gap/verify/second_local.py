"""Second local calculation. Work in a basis starting with the 27
quadrics from the eight-space. Generate all possible cubic probes confined
to the remaining ten variables by solving their linear equations.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from itertools import permutations
from rebuild import (assemble, basis, combinations, mat, nm, np, null, p,
                     product, rref)


def cubic(x, w):
    A = np.empty((9, 9, 9), dtype=np.int64)
    for i, j, k in np.ndindex(A.shape):
        A[i, j, k] = sum(s*r[i]*r[j]*r[k] for s, r in zip(w, x)) % p
    return A


def lower(A):
    # Evaluate the complete compound of each of 165 actual polars.
    # Its evaluation rank lower bounds the polynomial span.
    row = np.array(list(combinations(range(8), 3)))
    out = []
    for u in basis(9, 3):
        W = sum(A[j, :8, :8] for j in u) % p
        M = W[row[:, None, :, None], row[None, :, None, :]]
        det = 0
        for a, b, c in permutations(range(3)):
            s = 1 if (b-a) % 3 == 1 else -1
            det += s*M[:, :, 0, a]*M[:, :, 1, b]*M[:, :, 2, c]
        out.append(det.ravel() % p)
    assert nm(out).rank() == 165


def variation_rank(A):
    # Evaluate G(Mh,h,h) on sums of three basis vectors of K.
    rows = []
    for triple in basis(8, 3):
        h = np.bincount(triple, minlength=8)
        q = [h @ H[:8, :8] @ h for H in A]
        rows.append(np.outer(q, h).ravel() % p)
    assert len(rows) == 120
    return nm(rows).rank()


def variations(A):
    assert variation_rank(A) == 72
    print("Evaluation of the private variation has full rank 72.", flush=True)


def polynomial_rank(slices, d):
    a, b, n = slices.shape
    dom = basis(n, d)
    cod = {v:i for i, v in enumerate(basis(n, d+1))}
    M = np.zeros((len(cod), b, len(dom), a), dtype=np.int64)
    for j, u in enumerate(dom):
        for k in range(n):
            M[cod[tuple(sorted(u+(k,)))], :, j, :] = slices[:, :, k].T
    return nm(M.reshape(len(cod)*b, -1)).rank()


def partial(A):
    skew = []
    for h, k in combinations(range(8), 2):
        for j in range(8):
            row = np.zeros((9, 8), dtype=np.int64)
            row[:, h] = A[:, k, j]
            row[:, k] = -A[:, h, j]
            skew.append(row.ravel())
    S = null(np.array(skew).T)
    B = rref(null(A[:, :8, :8].reshape(9, -1)))
    assert S.shape == (153, 224) and B.shape == (55, 64)
    contraction = np.zeros((153, 64, 8), dtype=np.int64)
    for col, (i, j) in enumerate(combinations(range(8), 2)):
        for h in range(8):
            contraction[:, i*8+h, j] = S[:, 8*col+h]
            contraction[:, j*8+h, i] = -S[:, 8*col+h]
    R = contraction[:, (B != 0).argmax(axis=1)] % p
    assert not np.any((np.einsum('afk,fb->abk', R, B)-contraction) % p)
    Y = B.reshape(55, 8, 8).transpose(0, 2, 1)
    assert [polynomial_rank(Y, k) for k in [2, 3]] == [960, 2640]
    assert polynomial_rank(R, 2) == 3960
    print("Alternate ranks for hyperplanes and polar minors hold.", flush=True)


def pairs(A, n):
    i, j = np.array(basis(n, 2)).T
    return A[:, i, j]


def indices(n, a, b):
    cod = {v:i for i, v in enumerate(basis(n, a+b))}
    return np.array([[cod[tuple(sorted(x+y))] for y in basis(n, b)]
                     for x in basis(n, a)])


def product_rows(I, J, n, same):
    loc = indices(n, 2, 2)
    diag = basis(len(I), 2) if same else product(range(len(I)), range(len(J)))
    data = []
    for a, b in diag:
        row = np.zeros(loc.max()+1, dtype=np.int64)
        for c in np.flatnonzero(I[a]):
            row[loc[c]] += I[a, c]*J[b]
        data.append(row % p)
    return np.array(data)


def extend(A):
    small = null(pairs(A, 8))
    g = null(pairs(A[:8], 8))
    assert len(small) == 27 and len(g) == 28
    assert nm(product_rows(small, small, 8, True)).rank() == 321
    assert nm(product_rows(g, g, 8, True)).rank() == 322
    small9 = np.zeros((27, 45), dtype=np.int64)
    small9[:, [i for i, (_, j) in enumerate(basis(9, 2)) if j < 8]] = small
    J = null(pairs(A[:8], 9))
    M = np.vstack((small9, J, np.eye(45, dtype=np.int64)))
    piv = (rref(M.T) != 0).argmax(axis=1)
    assert len(J) == 37 and (piv[:27] == np.arange(27)).all()
    B = M[piv]
    assert not (pairs(A[:8], 9) @ B[:37].T % p).any()
    return B[:37], B[37:]


def multiplication(J):
    col = indices(9, 2, 1)
    X = np.zeros((37, 9, 165), dtype=np.int64)
    for j in range(9):
        X[:, j, col[:, j]] = J
    K = null(X.reshape(-1, 165).T)
    assert K.shape == (168, 333)
    assert polynomial_rank(K.reshape(168, 37, 9), 1) == 1169
    B = product_rows(J, J, 9, True)
    R = null(B.T)
    assert R.shape == (208, 703)
    i, j = np.array(basis(37, 2)).T
    t = J[:, -1]
    D = np.eye(37, dtype=np.int64)
    assert nm(R @ (D[i]*t[j, None]+D[j]*t[i, None])).rank() == 27
    return R, B


def cubic_system(R, n):
    ix = indices(n, 2, 1)
    M = np.zeros((ix.max()+1, n, len(R)), dtype=np.int16)
    for a in range(n):
        M[ix[:, a], a] = R.T
    return M.reshape(len(M), -1)


def local_probes(R, B, J, outside):
    # Work only on J/I_K. All products of restricted relations with
    # these ten variables must be killed by each probe.
    pick = np.array([i for i, (u, v) in enumerate(basis(37, 2)) if u >= 27])
    small = null(cubic_system(R[:, pick], 10).T)
    loc = indices(10, 2, 1)
    assert small.shape == (47, 220)
    # Obtain the values on S^4W by solving, separately for each fixed
    # first index. Extend to a quadratic outside J by multiplication.
    values = np.zeros((703, 10*len(small)), dtype=np.int64)
    values[pick] = small.T[loc].reshape(55, -1)
    i = (rref(B.T) != 0).argmax(axis=1)
    lifts = mat(nm(B[i]).solve(nm(values[i])))
    assert np.array_equal(B @ lifts % p, values)
    C = product_rows(J, outside, 9, False)
    D = np.zeros((37, 8, 37, len(small)), dtype=np.int64)
    D[:, :, 27:] = (C @ lifts % p).reshape(37, 8, 10, -1)
    R = (D-D.transpose(2, 1, 0, 3)).transpose(1, 0, 2, 3) % p
    piv = (rref(R.reshape(-1, len(small))) != 0).argmax(axis=1)
    assert len(piv) == 28
    return R[:, :, :, piv]


def exterior_kernel(R):
    # Intersect kernels of the maps to alternating three-tensors. Order
    # the unknowns by obstruction and then by quadratic.
    triples = np.array(list(combinations(range(37), 3)))
    W = np.eye(28*37, dtype=np.int64)
    for block in R[::-1]:
        K = W.reshape(len(W), 28, 37)
        M = np.zeros((len(W), len(triples)), dtype=np.int64)
        for i in range(37):
            for j, (a, b) in enumerate([(1, 2), (2, 0), (0, 1)]):
                col = np.flatnonzero(triples[:, j] == i)
                u, v = triples[col, a], triples[col, b]
                M[:, col] += K[:, :, i] @ block[u, v].T
        W = null(M.T) @ W % p
    assert len(W) == 47
    assert not W.reshape(47, 28, 37)[:, :, :27].any()


def check():
    x, w = assemble()
    U = [tuple(a[:8]) for a in x]
    assert len(set(U)) == 18 and all(any(a) for a in U)
    assert nm([[r[i]*r[j] for i, j in basis(8, 2)] for r in U]).rank() == 17
    A = cubic(x, w)
    lower(A)
    partial(A)
    variations(A)
    J, outside = extend(A)
    R, B = multiplication(J)
    T = local_probes(R, B, J, outside)
    exterior_kernel(T)
    print("Alternate obstruction calculation on the ten-dimensional quotient.",
          flush=True)
    assert nm(cubic_system(R, 37)).rank() == 6108
    print("Independent local product ranks and codimensions hold.", flush=True)


if __name__ == "__main__":
    check()
