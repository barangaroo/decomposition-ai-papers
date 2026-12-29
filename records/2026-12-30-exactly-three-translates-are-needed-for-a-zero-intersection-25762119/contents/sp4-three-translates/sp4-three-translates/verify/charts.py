"""Exact matrix checks on affine charts, using FLINT only for polynomial expansion."""
import argparse
from itertools import combinations_with_replacement
from math import comb, gcd, prod
import sys

if not __debug__:
    sys.exit("Run without -O.")

from flint import fmpz_mpoly_ctx


def basis(vectors):
    """Integer echelon form. All ranks are over the rationals."""
    pivots = {}
    for row in vectors:
        while row:
            i = min(row)
            if i not in pivots:
                pivots[i] = row
                break
            v = pivots[i]
            a, b = v[i], row[i]
            row = {k: a*x for k, x in row.items()}
            for k, x in v.items():
                row[k] = row.get(k, 0) - b*x
                if row[k] == 0:
                    del row[k]
            if row:
                content = gcd(*row.values())
                if content > 1:
                    row = {k: x//content for k, x in row.items()}
    return list(pivots.values())


def common(*spaces):
    # Kernel of (v0,...,vr) -> (v0-v1,...,v0-vr).
    def columns():
        for v in spaces[0]:
            yield {(i, k): x for i in range(1, len(spaces)) for k, x in v.items()}
        for i, space in enumerate(spaces[1:], 1):
            for v in space:
                yield {(i, k): -x for k, x in v.items()}
    return sum(map(len, spaces))-len(basis(columns()))


def graph(n, sym):
    k = n-4
    ctx = fmpz_mpoly_ctx.get(["X", "Y", "p", "q", "r"] + [f"z{i}" for i in range(2*k)])
    x, y, p, q, r, *uv = ctx.gens()
    u, v = uv[:k], uv[k:]
    z = [a*x+b*y for a, b in zip(u, v, strict=True)]
    if sym:
        def dot(a, b):
            if k == 1:
                return a[0]*b[0]
            return a[0]*b[1]+a[1]*b[0]+sum(i*j for i, j in zip(a[2:], b[2:], strict=True))
        first = -dot(u, u)*x+(r-dot(u, v))*y
        second = (-r-dot(u, v))*x-dot(v, v)*y
        assert not x*first+y*second+dot(z, z)
    else:
        assert k % 2 == 0
        omega = sum(u[i]*v[i+1]-v[i]*u[i+1] for i in range(0, k, 2))
        first, second = p*x+(q-omega)*y, q*x+r*y
        assert not first.derivative(1)-second.derivative(0)+omega
    return [x, y, first, second]+z


def image(monomials, label, d):
    a, b = label.derivative(0), label.derivative(1)
    def columns():
        for f in monomials:
            h = f
            for _ in range(d):
                h = a*h.derivative(1)-b*h.derivative(0)
            if h:
                yield {k: int(v) for k, v in h.to_dict().items()}
    return basis(columns())


def check_case(n, sym, m, d, mutate):
    def H(k):
        return comb(k+n-1, n-1) - (comb(k+n-3, n-1) if sym else 0)
    expected = H(m+d)-H(d-1)
    adjacent = m+1
    if n == 4:
        adjacent = (m+1+(m+2)**2//4 if d == 1 else 2*(m+1)+int(m % 2 == 0))
        if mutate and m == d == 2:
            adjacent -= 1
    xyz = graph(n, sym)
    a, b, opposite = xyz[:3]
    mon = [prod(t) for t in combinations_with_replacement(xyz, m+d)]
    A, B, C, L = [image(mon, row, d) for row in (a, b, opposite, a+b)]
    assert all(len(z) == expected for z in (A, B, C, L))
    pair = common(A, B)
    assert pair == adjacent, (n, sym, m, d, pair, adjacent)
    assert common(A, C) == m+1
    assert common(A, B, L) == m+1
    assert common(A, B, C) == 0
    if n >= 6:  # Three independent, pairwise orthogonal labels.
        assert common(A, B, image(mon, xyz[4], d)) == 0
    return expected, pair


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    cases = [(4, False, 1, 1), (5, True, 2, 1), (4, False, 2, 2)]
    if not args.base:
        cases += [(4, False, m, d) for m in range(1, 9) for d in range(1, 5)]
        cases += [(5, True, m, d) for m in range(1, 6) for d in range(1, 4)]
        cases += [(n, sym, m, d) for n, sym in [(6, False), (6, True), (7, True)]
                  for m, d in [(1, 1), (2, 1), (1, 2)]]
    results = {}
    for case in dict.fromkeys(cases):
        results[case] = check_case(*case, args.mutate)
    print(len(results), "distinct charts and degrees checked. Single and adjacent dimensions at the base cases:",
          [results[case] for case in cases[:3]])
