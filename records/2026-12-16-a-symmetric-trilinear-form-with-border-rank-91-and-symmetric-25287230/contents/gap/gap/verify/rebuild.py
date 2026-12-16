"""Second construction. No imports from the first calculation.

Use FLINT rational matrices, reversed tag order, reference label 1 and
polynomial bases obtained by removing two roots at a time.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path
import numpy as np
import flint as fl

p = 1009
F = fl.fmpq
roots = [F(13, 29), F(2), F(13, 27), F(7, 23), F(1)]
labels = [a*a for a in roots]


def red(a):
    return int(a.numerator)*pow(int(a.denominator), -1, p) % p


def nm(M):
    m = np.asarray(M)
    assert m.ndim == 2 and m.dtype.kind in 'iu'
    return fl.nmod_mat((m % p).tolist(), p)


def mat(M):
    return np.array(M.tolist(), dtype=np.int64)


def rref(M):
    U, d = nm(M).rref()
    return mat(U)[:d]


def null(M):
    # Solve by free columns in a reduced row basis.
    H = rref(M)
    piv = (H != 0).argmax(axis=1)
    free = np.setdiff1d(np.arange(H.shape[1]), piv)
    Z = np.zeros((len(free), H.shape[1]), dtype=np.int64)
    Z[:, free] = np.eye(len(free), dtype=np.int64)
    Z[:, piv] = -H[:, free].T % p
    return Z


def basis(n, d):
    return list(combinations_with_replacement(range(n), d))


def diag(values):
    return fl.fmpq_mat([[x if i == j else 0 for j in range(len(values))]
                        for i, x in enumerate(values)])


def mirrors():
    rows = Path(__file__).with_name("rows.txt").read_text().strip().splitlines()
    assert len(rows) == 8
    w = [45600, 1026]+8*[1, -1]
    B = diag(w)
    I = diag(18*[1])
    R = diag(18*[1])
    for line in rows:
        u = fl.fmpq_mat([[int(i) for i in line.split()]])
        d = (u*B*u.transpose())[0, 0]
        assert red(d)
        R = (I-(u.transpose()*u*B)*(2/d))*R
    assert R.transpose()*B*R == B
    private, mass = [], []
    for i, a in enumerate(w):
        h = R[i, 0]
        assert red(h)
        mass.append(a*h*h)
        private.append([(R[i, j]+R[i, j+1])/h for j in range(16, 0, -2)]
                       +[R[i, 1]/h])
    return private, mass


def design():
    # The six weights are A divided by the derivative of t D.
    # Generate y by the recurrence on its four entries.
    points = labels+[F(0)]
    outs = []
    for a in points:
        derivative = prod(a-b for b in points if b != a)
        b = a*(a+1)+1
        h = (b*b+a)/(a+1)
        y = [b/h]
        for u in [1, 0, -1]:
            y.append(a*y[-1]-u)
        mu = h/derivative
        if a:
            d = 1/(a*mu)
            v = [a**i*a/derivative for i in range(4)]
        else:
            d, v = F(0), [F(0)]*4
        outs.append((mu, d, y, v))
    return outs


def frame(private, mass, b):
    points = []
    for i, a in enumerate(labels+[F(0)]):
        mu, d, y, v = b[i]
        assert red(mu)
        assert red(a) == (5-i)
        if not a:
            points.append(([F(1)]+40*[F(0)]+y, mu, a))
            continue
        assert red(d)
        t = (d*45600/(mu*1026)).sqrt()
        # A sign matters for cubic terms.
        if t*3 != 20*roots[i]*d:
            t = -t
        assert t*3 == 20*roots[i]*d
        for x, w in zip(private, mass):
            r = [F(1)]+[F(0)]*(8*i)+x[:8]+[F(0)]*(32-8*i)
            points.append((r+[u+t*x[8]*v0 for u, v0 in zip(y, v)], w*mu/45600, a))
    return points


def frame_checks(points, *, report=True):
    X = fl.fmpq_mat([r+[a] for r, w, a in points])
    gram = X.transpose()*diag([w for r, w, a in points])*X
    assert X.nrows() == 91 and X.ncols() == 46
    assert gram == diag(45*[0]+[1])
    assert nm([[red(x) for x in row] for row in X.tolist()]).rank() == 46
    Y = fl.fmpq_mat([r for r, w, a in points])
    assert Y.transpose()*diag([w*a for r, w, a in points])*Y == diag(44*[0]+[1])
    assert all(red(w) for r, w, a in points)
    if report:
        print("Reconstructed the 91-point frame and the 46-column Gram identities.",
              flush=True)


def core(omit=-1):
    b = design()
    used = [i for i in range(5) if i != omit]
    n = len(used)-1
    # f_i(t)=(a_i-a_ref) product_{j != i,ref}(t-a_j).
    # The omitted label, if any, is kept in this product.
    T = []
    for i in used[:n]:
        a = labels[i]
        f = [a-labels[used[-1]]]
        for z in labels:
            if z != a and z != labels[used[-1]]:
                f = [r-z*s for r, s in zip([0]+f, f+[0])]
        T.append(f)
    y, v, mu, s, kappa = [], [], [], [], []
    for i, (u, d, Y, V) in enumerate(b):
        def access(w):
            return [red(sum(x*z for x, z in zip(line, w))) for line in T]
        y.append(access(Y))
        v.append(access(V))
        mu.append(red(u))
        if i < 5:
            s.append(red(1/d))
            kappa.append(red(d*d*d/u))
    for i, a in enumerate(used):
        assert v[a] == ([p-1]*n if i == n else [int(i == j) for j in range(n)])
    if omit >= 0:
        assert v[omit] == [0]*n
    L = [red(r[-1]) for r in T]

    def entry(i, j, k):
        out = 3*L[i]*L[j]*L[k]
        for r in range(6):
            out += mu[r]*y[r][i]*y[r][j]*y[r][k]
            if r < 5:
                out += pow(s[r], -1, p)*sum(
                    v[r][a]*v[r][b]*y[r][c] for a, b, c in [(i,j,k),(k,i,j),(j,k,i)])
        return out % p

    A = [[[entry(i, j, k) for k in range(n)] for j in range(n)] for i in range(n)]
    return A+[[[0]*n for j in range(n)]], [v[i] for i in used], kappa, s, y, [
        [red(x) for x in row] for row in T]


def assemble():
    private, w = mirrors()
    frame_checks(frame(private, w, design()))
    return [[red(a) for a in x] for x in private], [red(a) for a in w]


if __name__ == "__main__":
    assemble()
    for j in range(-1, 5):
        core(j)
