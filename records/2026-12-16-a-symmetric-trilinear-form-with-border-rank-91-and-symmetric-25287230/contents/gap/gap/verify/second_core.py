"""Polynomial verification of the exceptional locus on the core."""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from functools import lru_cache
from math import prod
from symbolic import (basis, combinations, core, defect, fl, nm, np, null, p,
                      product, rref, to_matrix, variables)


def test_cores():
    for omit in range(-1, 5):
        A, v = core(omit)[:2]
        n = len(A)-1
        x = variables(n)
        f = sum(A[i][j][k]*x[i]*x[j]*x[k] for i, j, k in product(range(n), repeat=3))
        eqs = [f.derivative(i)*prod(x[a] for a in t) for i in range(n)
               for t in basis(n, n-1)]
        mon = basis(n, n+1)
        assert nm(to_matrix(eqs, mon)).rank() == len(mon)
        s = list(x)+[-sum(x)]
        P = [[sum(A[i][j][k]*s[k] for k in range(n)) for j in range(n)]
             for i in range(n+1)]
        O = [[0]*n]*n
        assert not any(t for r in defect(A, v, P, [2*u for u in s], 1, O) for t in r)
        B = columns(A, v)
        assert nm([[z for row in M for z in row] for M in B]).rank() == len(B)
        if omit < 0:
            # On a tuple of three tags include the common coefficient lambda
            # directly, alongside the ten symmetric coefficients.
            for subset in combinations(range(5), 3):
                X = []
                for a in subset:
                    X.append([0]+[v[a][i]*v[a][j] for i, j in basis(n, 2)])
                    X.append([1]+[-A[a][i][j] for i, j in basis(n, 2)])
                assert nm(X).rank() == 6
    print("Polynomial test on the full core and all restrictions.", flush=True)


def columns(A, v):
    n = len(A)-1
    O = [[0]*n]*n
    out = []
    for i, j in combinations(range(n), 2):
        P = [[0]*n for _ in range(n+1)]
        P[i][j], P[j][i] = 1, -1
        out.append(defect(A, v, P, [0]*(n+1), 1, O))
    return out


def mixed(A, v):
    # Polynomials in 10 symmetric and 6 alternating entries.
    x = variables(16)
    loc = {t:i for i, t in enumerate(basis(4, 2))}
    Q = [[x[loc[tuple(sorted((i, j)))]] for j in range(4)] for i in range(4)]
    P = [[0]*4 for _ in range(5)]
    for h, (i, j) in enumerate(combinations(range(4), 2)):
        P[i][j], P[j][i] = x[10+h], -x[10+h]
    H = defect(A, v, P, [0]*5, 1, Q)
    cubics = [H[i][j]*x[k] for i, j in basis(6, 2) for k in range(10)]
    M = to_matrix(cubics, basis(10, 3)+list(product(range(10), range(10, 16))))
    # Cancel the degree-three terms using a left annihilator.
    R = null(M[:, :220].T) @ M[:, 220:] % p
    D = null(R)
    assert D.shape == (14, 60)
    w = variables(14)
    T = [[sum(w[h]*int(D[h, 6*i+j]) for h in range(14)) for j in range(6)]
         for i in range(10)]
    eqs = [T[i][a]*T[j][b]-T[i][b]*T[j][a]
           for a, b in combinations(range(6), 2) for i, j in combinations(range(10), 2)]
    tests = []
    for a in range(6):
        def q(i, j):
            return T[loc[tuple(sorted((i, j)))]][a]
        for i, j in combinations(range(4), 2):
            for k, l in combinations(range(4), 2):
                tests.append(q(i, k)*q(j, l)-q(i, l)*q(j, k))
    for L in [eqs, eqs+tests]:
        assert nm(to_matrix(L, basis(14, 2))).rank() == 84
    print("Symbolic mixed equations: dimensions 14 and 21.", flush=True)


def dets(M):
    @lru_cache(maxsize=None)
    def det(indices):
        if not indices:
            return 1
        k = len(indices)-1
        return sum((-1)**(k-i)*M[t][k]*det(indices[:i]+indices[i+1:])
                   for i, t in enumerate(indices))
    return det


def curve(A, v, T):
    x = variables(4)
    z = [sum(x[j]*row[j] for j in range(4)) for row in T]
    P = [[a*b for b in z] for a in z]+[[0]*4]
    H = columns(A, v)+[defect(A, v, P, [0]*5, 1, [[0]*4]*4)]
    code = {t:i for i, t in enumerate(combinations(range(4), 2))}
    W = []
    for a in range(6):
        for i, j, k in combinations(range(4), 3):
            W.append([z[i]*r[a][code[j,k]]-z[j]*r[a][code[i,k]]+z[k]*r[a][code[i,j]]
                      for r in H])
    # Select a different row basis in reverse order, by polynomial independence.
    M, seen = [], []
    D = variables(11)
    for r in W[::-1]:
        data = sum(D[j+4]*f.compose(*D[:4]) for j, f in enumerate(r))
        col = [t+(i,) for t in basis(4, 1) for i in range(4, 10)]
        col += [t+(10,) for t in basis(4, 3)]
        if nm(to_matrix(seen+[data], col)).rank() > len(seen):
            M.append(r)
            seen.append(data)
    assert len(M) == 14
    determinant = dets(M)
    eq = [determinant(ids) for ids in combinations(range(14), 7)]
    q = [x[i]*x[j+1]-x[i+1]*x[j] for i, j in combinations(range(3), 2)]
    desired = [prod(q[i] for i in a)*prod(x[i] for i in b)
               for a in basis(3, 3) for b in basis(4, 3)]
    for polys in [desired, eq, eq+desired]:
        assert nm(to_matrix(polys, basis(4, 9))).rank() == 92

    # Substitute the parametrization directly. Compute symbolic gcds of
    # five-row minors until the unit ideal is reached.
    t, = variables(1)
    point = [1+0*t, t, t**2, t**3]
    J = [[f.compose(*point) for f in row] for row in M]
    y = [u.compose(*point) for u in z]
    a = [u*y[j].derivative(0)-u.derivative(0)*y[j] for i, u in enumerate(y)
         for j in range(i+1, 4)]
    for row in J:
        assert not row[6] and not sum(u*r for u, r in zip(a, row))
    g = None
    for i in range(6):
        N = [[r[(j+i) % 6] for j in range(5)] for r in J]
        d = dets(N)
        for indices in combinations(range(14), 5):
            b = d(indices)
            if b:
                g = b if g is None else g.gcd(b)
                if g.is_one():
                    break
        if g is not None and g.is_one():
            break
    assert g is not None and g.is_one()
    # Degree 3 and 9 coefficients give the matrix at infinity.
    at = np.array([[int(f.to_dict().get((3 if j < 6 else 9,), 0))
                    for j, f in enumerate(r)] for r in J])
    u = [T[i][3]*T[j][2]-T[i][2]*T[j][3] for i, j in combinations(range(4), 2)]
    assert nm(at).rank() == 5 and not at[:, -1].any() and not (at[:, :6] @ u % p).any()
    print("Symbolic minors, gcd and kernel on the parameter line.", flush=True)


def check():
    test_cores()
    A, v, *_, T = core()
    mixed(A, v)
    curve(A, v, T)


if __name__ == "__main__":
    check()
