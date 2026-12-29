"""Replay the fixed-list certificates with signed integer determinants and FLINT."""
from itertools import combinations, combinations_with_replacement
from math import prod
from pathlib import Path
import json
import sys

if not __debug__:
    sys.exit("Run without -O.")

from flint import fmpz_mat as Mat, fmpz_mpoly_ctx


def group():
    eye = Mat([[int(i == j) for j in range(4)] for i in range(4)])
    def unit(i, j):
        out = Mat(4, 4)
        out[i, j] = 1
        return out
    g = unit(1, 0)+unit(2, 1)+unit(3, 2)-unit(0, 3)
    h = (eye+unit(0, 1)-unit(3, 2))*(eye+unit(1, 3))
    j = g*g
    k = -j*(h*g).transpose()*j
    assert h*g*k == eye
    return eye, g, h, k


def action(m, x):
    if len(x) == 4:
        return [sum(m[i, j]*x[j] for j in range(4)) for i in range(4)]
    a, b, c, d, e = x
    # Primitive skew matrix, transported by congruence.
    P = [[0,a,e,c], [-a,0,d,-e], [-e,-d,0,b], [-c,e,-b,0]]
    def entry(i, j):
        return sum(m[i, k]*P[k][l]*m[j, l] for k in range(4) for l in range(4))
    assert entry(0, 2) == -entry(1, 3)
    return [entry(0, 1), entry(2, 3), entry(0, 3), entry(1, 2), entry(0, 2)]


def determinant(cert, n, degree, mutate):
    x = fmpz_mpoly_ctx.get([f"x{i}" for i in range(n)]).gens()
    forms = []
    if n == 5:
        q = x[0]*x[1]+x[2]*x[3]+x[4]**2
        forms.extend(xi*q for xi in x)
    for a, b, c in combinations([action(t, x) for t in group()], 3):
        for i, j, k in combinations(range(n), 3):
            minor = (a[i]*(b[j]*c[k]-b[k]*c[j]) -
                     b[i]*(a[j]*c[k]-a[k]*c[j]) +
                     c[i]*(a[j]*b[k]-a[k]*b[j]))
            forms.extend(prod(t)*minor for t in combinations_with_replacement(x, degree-3))
    monomials = [prod(t) for t in combinations_with_replacement(x, degree)]
    assert [len(forms), len(monomials)] == cert["shape"]
    ids = cert["rows_zero_based"].copy()
    assert len(ids) == len(monomials) and all(0 <= i < len(forms) for i in ids)
    if mutate:
        ids[-1] = ids[0]
    powers = [next(iter(m.to_dict())) for m in monomials]
    matrix = Mat([[row.get(k, 0) for k in powers] for row in (forms[i].to_dict() for i in ids)])
    return int(matrix.det())


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("moves_certificate.json").read_text())
    values = [determinant(data["standard"], 4, 5, "--mutate" in sys.argv),
              determinant(data["primitive"], 5, 3, "--mutate" in sys.argv)]
    assert all(v % 2 for v in values), values
    assert values == [20951, 9366465], values
    print("Odd signed determinants:", *values)
