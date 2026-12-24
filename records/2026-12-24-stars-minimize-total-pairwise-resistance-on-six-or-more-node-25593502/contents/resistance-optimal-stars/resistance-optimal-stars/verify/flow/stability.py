"""Certify the restricted quadratic stability inequality on every required cone."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from collections import Counter
from itertools import combinations
from math import comb, factorial
import numpy as np
from cone_screen import graph_cases, orderings, forests, multiply, nx
from order import prove_coverage, VALUES


def data(n, m):
    # y_j = S + (8-m) u_j, u_j = z_j+...+z_m, S=sum_j u_j.
    y = [[i+(8-m)*(j <= i) for i in range(1, m+1)] for j in range(1, m+1)]
    total = [8*i for i in range(1, m+1)]
    assert [sum(col) for col in zip(*y)] == total
    rows = {}
    for size in (n-2, n-1):
        for sub in combinations(range(m), size):
            p = {(0,)*m: 1}
            for i in sub:
                p = multiply(multiply(p, y[i]), y[i])
            if size == n-2:
                for _ in range(4):
                    p = multiply(p, total)
                rows[sub] = {e: 8*v for e, v in p.items()}
            else:
                part = Counter()
                for vec, fac in [(total, 7)]+[(a, n) for a in y]:
                    for e, v in multiply(multiply(p, vec), vec).items():
                        part[e] += v*fac
                rows[sub] = part
    exp = sorted(next(iter(rows.values())))
    assert len(exp) == comb(2*n+m-1, m-1)
    assert all(len(r) == len(exp) for r in rows.values())
    arr = np.array([[r[e] for e in exp] for r in rows.values()], dtype=object)
    assert all(type(v) is int and v > 0 for v in arr.flat)
    return {s:i for i, s in enumerate(rows)}, exp, arr


def certify(coeff, exp, n, m, cycle):
    assert coeff.shape[1] == len(exp)
    assert (coeff >= 0).all()
    pure = exp.index((0,)*(m-1)+(2*n,))
    if cycle:
        assert (coeff[:, pure] == 0).all()
        for i in range(m-1):
            e = [0]*(m-1)+[2*n-2]
            e[i] = 2
            assert (coeff[:, exp.index(tuple(e))] > 0).all()
    else:
        assert (coeff[:, pure] > 0).all()


def run(n, m):
    idx, exp, arr = data(n, m)
    cases = list(graph_cases(n, m))
    labelled = prove_coverage(n, m, cases)
    count = winning = 0
    for g in cases:
        basis = list(forests(g))
        orders = list(orderings(g))
        signs = np.zeros((len(orders), len(idx)), dtype=object)
        for i, order in enumerate(orders):
            rank = {v:j for j,v in enumerate(order)}
            for sub, value in basis:
                key = tuple(sorted(rank[j] for j in sub))
                signs[i, idx[key]] = value if len(sub) == n-2 else -VALUES[n]
        assert all(type(v) is int for v in signs.flat)
        coeff = signs @ arr
        cycle = all(d == 2 for _,d in g.degree())
        certify(coeff, exp, n, m, cycle)
        code = nx.to_graph6_bytes(g, header=False).strip().decode()
        print('graph', n, m, code, len(orders), int(coeff.min()), int(coeff[:,0].min()), flush=True)
        count += len(orders)
        winning += cycle
    assert count * factorial(n) == labelled * factorial(m)
    assert winning == int(m == n)
    print('stability', n, m, count, len(exp), flush=True)


if __name__ == '__main__':
    for n, m in [(4,4), (5,5), (5,6)]:
        run(n, m)
