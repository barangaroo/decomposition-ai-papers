"""Second finite elimination by compatible slices of a symmetric tensor."""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from symbolic import (basis, finite_equations, fl, nm, np, null, p, rref, to_matrix)
from rebuild import mat


def contracted(U):
    """U is a row basis on degree 2. Keep dual cubics that vanish on all
    coordinate multiples. Return a basis of cubics and the contraction maps.
    """
    loc = {t:i for i, t in enumerate(basis(25, 3))}
    ix = np.array([[loc[tuple(sorted((i, a, b)))] for a, b in basis(25, 2)]
                   for i in range(25)])
    V = np.zeros((25, len(U), 2925), dtype=np.int64)
    for i, a in enumerate(ix):
        V[i][:, a] = U
    Z = null(V.reshape(-1, 2925))
    # Slice on any one coordinate. Shape: 25 by 325 by dim Z.
    return Z.T[ix]


def multiply(A, B):
    return mat(nm(A)*nm(B))


def controls(Z, steps, display=False):
    # Test all contractions against earlier slices. A prospective affine
    # solution gives compatible slices because all are multiples of one
    # cubic evaluation. At each step P_i maps free coordinates to slice i.
    # A[0] is the coordinate h=1. All directions together form a basis.
    m = Z.shape[-1]
    parts = [np.eye(m, dtype=np.int64)]
    for i in range(1, steps):
        left = multiply(Z[i], np.hstack(parts))
        left = left.reshape(325, i, -1).transpose(1, 0, 2).reshape(325*i, -1)
        right = Z[:i].reshape(325*i, m)
        K = null(np.hstack([left, -right])).T
        M = multiply(np.vstack(parts), K[:-m])
        parts = list(M.reshape(i, m, -1))+[K[-m:]]
        if display:
            print(i, K.shape[1], nm(parts[0]).rank(),
                  nm(multiply(Z[0], parts[0])).rank(), flush=True)
    return parts


def quartic(U, steps, display=False):
    Z = contracted(U)
    # Change the directions after the first. Use a Vandermonde basis.
    A = np.array([[pow(i, j, p) for j in range(25)] for i in range(25)])
    assert nm(A).rank() == 25 and sum(A[0]) == 1
    V = multiply(A, Z.reshape(25, -1)).reshape(Z.shape)
    parts = controls(V, steps, display=display)
    return parts, V


def check(display=False):
    eq, s, h = finite_equations()
    U = rref(to_matrix(eq, basis(25, 2)))
    assert U.shape == (64, 325)
    for n in [111, 139, 140, 145]:
        Z = contracted(U)
        U = null(Z[0].T)
        assert U.shape == (n, 325)
        print("Dual cubic extension", n, flush=True)
    # Necessary conditions from a subset already give the first two
    # ranks. The last stage uses a full basis of twenty-five directions.
    for n, steps in [(207, 7), (260, 4), (260, 25)]:
        parts, V = quartic(U, steps, display)
        U = null(multiply(V[0], parts[0]).T)
        assert U.shape == (n, 325)
        print("Compatible quartic slices", n, flush=True)
    assert parts[0].shape[1] == 80
    # Each solution with h=1 gives s_i^2-s_i=0 if these squares
    # annihilate every compatible fourth order tensor.
    A = np.array([[pow(i, j, p) for j in range(25)] for i in range(25)])
    S = mat(nm(A).inv())
    M = multiply(S, np.array(parts).reshape(25, -1)).reshape((25,)+parts[0].shape)
    Z = multiply(S, V.reshape(25, -1)).reshape(V.shape)
    at = {t:i for i, t in enumerate(basis(25, 2))}
    for u in s:
        row = np.zeros(80, dtype=np.int64)
        for t, c in ((squared, int(coef)) for squared, coef in ((u*u-u*h)**2).terms()):
            i, j, k, l = [a for a in range(25) for _ in range(int(t[a]))]
            row += c*(Z[j, at[(k, l)]] @ M[i] % p)
        assert not (row % p).any()
    print("All five identities follow by the dual calculation.", flush=True)


if __name__ == "__main__":
    check()
