"""Basis conventions. A quadratic in the domain has coordinates indexed by i <= j.
A trilinear form is stored as a symmetric array, with no multinomial factors.
All products below are integer or finite field operations.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

import itertools
from math import comb
import numpy as np
from flint import nmod_mat
from data import P


def mon(n, d):
    return list(itertools.combinations_with_replacement(range(n), d))


def exterior(n, d):
    return list(itertools.combinations(range(n), d))


def ft(M):
    A = np.asarray(M)
    assert A.ndim == 2 and A.dtype.kind in 'iu'
    if A.min() < 0 or A.max() >= P:
        A = A % P
    return nmod_mat(A.tolist(), P)


def arr(M):
    return np.asarray(M.tolist(), dtype=np.int64)


def rank(M):
    return ft(M).rank()


def kernel(M):
    X, d = ft(M).nullspace()
    return arr(X)[:, :d]


def reduce_rows(M):
    X, r = ft(M).rref()
    return arr(X)[:r]


def coords(M):
    """Return R and pivots J, where R is a row basis of M and R[:,J]=I."""
    R = reduce_rows(M)
    J = np.argmax(R != 0, axis=1)
    assert np.array_equal(R[:, J], np.eye(len(R), dtype=np.int64))
    return R, J


def inverse(M):
    return arr(ft(M).inv())


def ordinary(M):
    """S^2 V^* entries, restricted to one representative per pair."""
    i, j = np.array(mon(M.shape[-1], 2)).T
    return M[..., i, j]


def pairs_table(I, n):
    """Array indexed by quartic and ordered pair of basis indices of I."""
    q = mon(n, 2)
    out = {t:i for i, t in enumerate(mon(n, 4))}
    X = np.zeros((len(out), len(I), len(I)), dtype=np.int64)
    for i, u in enumerate(q):
        for j, v in enumerate(q):
            X[out[tuple(sorted(u+v))]] += np.outer(I[:, i], I[:, j])
    return X % P


def mul_quadrics(I, n):
    X = pairs_table(I, n)
    i, j = np.array(mon(len(I), 2)).T
    return X[:, i, j]


def multiply_linear(T, degree):
    """Rows of linear forms with values in a vector space, times all monomials.
    T is indexed by source row, variable, vector coordinate.
    """
    rows, n, target = T.shape
    inputs = mon(n, degree)
    outputs = {a:i for i, a in enumerate(mon(n, degree+1))}
    X = np.zeros((len(inputs), rows, len(outputs), target), dtype=np.int64)
    for j, a in enumerate(inputs):
        for b in range(n):
            X[j, :, outputs[tuple(sorted(a+(b,)))]] = T[:, b]
    return X.reshape(len(inputs)*rows, -1)
