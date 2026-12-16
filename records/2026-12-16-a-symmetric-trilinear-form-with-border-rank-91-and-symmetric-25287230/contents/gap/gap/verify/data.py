"""Rational construction and the entries used in the finite calculations."""

if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from fractions import Fraction as Q
from math import prod, isqrt
from pathlib import Path
import numpy as np

P = 1009
ROOTS = [Q(1), Q(7, 23), Q(13, 27), Q(2), Q(13, 29)]
MASS, VAR = 45600, 1026


def mod(x):
    def reduce_one(a):
        a = Q(a)
        return a.numerator * pow(a.denominator, -1, P) % P
    return np.vectorize(reduce_one, otypes=[np.int64])(x)


def mirrors():
    data = Path(__file__).with_name("rows.txt").read_text(encoding="ascii")
    lines = [[int(t) for t in line.split()] for line in data.splitlines()]
    assert len(lines) == 8 and all(len(row) == 18 for row in lines)
    return lines


def local_table():
    # Start with e0, e1, e2+e3, ..., e16+e17. Reflect all ten columns.
    diag = list(map(Q, [MASS, VAR] + [1, -1] * 8))
    columns = [[Q(i == 0), Q(i == 1)] +
               [Q(i in (2*j+2, 2*j+3)) for j in range(8)] for i in range(18)]
    for r in mirrors():
        a = sum(q*u*u for q, u in zip(diag, r))
        assert a and mod(a)
        vec = [2 * sum(q*u*x for q, u, x in zip(diag, r, col)) / a
               for col in zip(*columns)]
        columns = [[x - u*v for x, v in zip(row, vec)] for u, row in zip(r, columns)]
    # Normalize by the first column. Move the centered variable to the end.
    z = np.array(columns, dtype=object)
    assert np.all(mod(z[:, 0]) != 0)
    weights = np.array(diag, dtype=object) * z[:, 0]**2
    z = z / z[:, :1]
    assert np.array_equal(z.T @ (weights[:, None] * z), np.diag([MASS, VAR] + [0]*8))
    return z[:, list(range(2, 10)) + [1]], weights


def core_table():
    a = [q*q for q in ROOTS]
    assert list(mod(a)) == [1, 2, 3, 4, 5]
    v, mu, delta, y = [], [], [], []
    for t in a + [Q(0)]:
        D = prod(t-s for s in a if s != t)
        A = t**3 + t**2 + 2*t + 1
        mu.append(A / (D*t if t else D))
        y.append([(t*t+t+1)/A, -(t+1)/A, -t*(t+1)/A, (2*t+1)/A])
        if t:
            delta.append(D/A)
            v.append([t**j/D for j in range(4)])
    v, mu, delta, y = (np.array(q, dtype=object) for q in (v, mu, delta, y))
    assert all(mod(mu)) and all(mod(delta))
    assert not np.any(v.sum(axis=0))
    assert (np.array(a, dtype=object) @ v == [0, 0, 0, 1]).all()
    return v, mu, delta, y


def witness():
    X, w = local_table()
    v, mu, delta, y = core_table()
    labels, omega, rows = [], [], []
    for i, root in enumerate(ROOTS):
        scale = Q(20, 3) * root * delta[i]
        assert scale**2 * VAR * mu[i] == MASS * delta[i]
        for row, weight in zip(X, w):
            cols = [Q(0)] * 40
            cols[i*8:i*8+8] = row[:8]
            rows.append([Q(1)] + cols + list(y[i] + scale*row[-1]*v[i]))
            omega.append(weight * mu[i] / MASS)
            labels.append(root**2)
    rows.append([Q(1)] + [Q(0)] * 40 + list(y[-1]))
    omega.append(mu[-1])
    labels.append(Q(0))
    return tuple(np.array(r, dtype=object) for r in (rows, omega, labels))


def core_data():
    v, mu, delta, y = core_table()
    A = np.empty((4, 4, 4), dtype=object)
    for i, j, k in np.ndindex(A.shape):
        A[i, j, k] = sum(mu * y[:, i] * y[:, j] * y[:, k]) + sum(
            delta * (v[:, i]*v[:, j]*y[:-1, k] + v[:, i]*v[:, k]*y[:-1, j]
                     + v[:, j]*v[:, k]*y[:-1, i]))
    A[-1, -1, -1] += 3
    entries = {}
    for t in np.ndindex(A.shape):
        assert entries.setdefault(sum(t), A[t]) == A[t]
    return mod(A), mod(v), mod(delta**3 / mu[:5]), mod(1/delta), mod(y)


def check():
    from flint import nmod_mat
    assert P > 91 and all(P % i for i in range(2, isqrt(P)+1))
    R, w, a = witness()
    assert R.shape == (91, 45) and (R[:, 0] == 1).all()
    assert np.all(mod(w) != 0)
    assert not np.any(R.T @ (w[:, None] * R))
    L = np.eye(45, dtype=object)[-1]
    assert np.array_equal(R.T @ ((w*a)[:, None]*R), np.outer(L, L))
    assert w @ (a*a) == 1
    assert nmod_mat(mod(R).tolist(), P).rank() == 45
    X, W = local_table()
    assert np.array_equal(mod([MASS, VAR]), [195, 17])
    A, V, K, S, Y = core_data()
    assert S.sum() % P == 0 and np.all(K != 0)
    print("Rational checks: 91 rows, span 45, zero Gram, label Gram of rank one.",
          flush=True)


if __name__ == "__main__":
    check()
