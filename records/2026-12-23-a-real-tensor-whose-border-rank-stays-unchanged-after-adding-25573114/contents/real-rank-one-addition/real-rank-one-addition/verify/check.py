"""Integer remainder and quadratic checks for the 21-node example."""
if not __debug__:
    raise SystemExit("Verification requires assertions")

from itertools import combinations, combinations_with_replacement
from math import isqrt


NODES = tuple(range(1, 22))
LEFT = (0, 1, 3, 6, 9, 10, 11)
RIGHT = (5, 13, 14, 18, 19, 20)
LEFT_AUG = LEFT + (15, 16, 2)
RIGHT_AUG = RIGHT + (15, 16, 17, 8)
OLD = tuple(i for i in range(21) if i not in (0, 1, 6))
ORDER = (0,) * 7 + (3, 3, 1)
DUAL_ORDER = (0,) * 6 + (3, 3, 3, 1)
FIELDS = (101, 1009)


def polynomial(nodes):
    """Monic product of linear factors, coefficients in ascending order."""
    p = [1]
    for t in nodes:
        p = [a - t*b for a, b in zip([0] + p, p + [0])]
    return p


def reductions(nodes):
    p = polynomial(nodes)
    n = len(nodes)
    a = [1] + [0] * (n - 1)
    powers = []
    for _ in range(37):
        powers.append(a)
        a = [x - a[-1]*y for x, y in zip([0] + a[:-1], p)]
    return powers


def rank(rows, p):
    """Streaming elimination. Input rows need not be independent."""
    basis = {}
    for r in rows:
        a = [v % p for v in r]
        for j, c in enumerate(a):
            if not c:
                continue
            if j in basis:
                pivot = basis[j]
                # Update in place so enumerate sees the new entries.
                for k in range(j, len(a)):
                    a[k] = (a[k] - c*pivot[k]) % p
            else:
                inv = pow(c, -1, p)
                basis[j] = [v*inv % p for v in a]
                break
    return len(basis)


def concrete(nodes=NODES):
    """Return all 20 integer 9 by 9 slices, in increasing order excluding 6."""
    assert len(nodes) == 21 and len(set(nodes)) == 21 and min(nodes) > 0
    r = reductions(nodes)
    def entry(g, i, j):
        if g in OLD and i < 7 and j < 6:
            return r[g+LEFT[i]][RIGHT[j]]
        if g in (0, 1) and i in (7, 8):
            return int(j-6 == i-7+g)
        return 0
    return [[[entry(g, i, j) for j in range(9)] for i in range(9)]
            for g in range(21) if g != 6]


def test_limit(slices, nodes=NODES, left=LEFT_AUG, right=RIGHT_AUG,
               u=ORDER, v=DUAL_ORDER):
    r = reductions(nodes)
    assert len(left) == len(right) == len(u) == len(v) == 10
    assert len(slices) == 20
    total = support = 0
    for g in range(21):
        cost = 6 if g in (0, 1) else 2 if g == 6 else 0
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                coeff = r[g+a][b]
                exponent = u[i] + v[j] - cost
                assert coeff == 0 or exponent >= 0
                if g == 6 or i == 9 or j == 9:
                    expected = int(g == 6 and i == j == 9)
                else:
                    expected = slices[g-int(g > 6)][i][j]
                assert (coeff if exponent == 0 else 0) == expected
                total += 1
                support += int(expected != 0)
    assert total == 2100
    if tuple(nodes) == NODES:
        assert support == 283
    return total, support


def quadratic_rows(matrices, p):
    """Coefficient rows for each two by two minor of the generic matrix."""
    pairs = list(combinations_with_replacement(range(18), 2))
    for i, k in combinations(range(7), 2):
        for j, l in combinations(range(6), 2):
            row = []
            for a, b in pairs:
                x, y = matrices[a], matrices[b]
                v = x[i][j]*y[k][l] - x[i][l]*y[k][j]
                if a != b:
                    v += y[i][j]*x[k][l] - y[i][l]*x[k][j]
                row.append(v % p)
            yield row


def test_quadratics(slices, fields=FIELDS):
    fields = tuple(fields)
    assert fields == (101, 1009)
    matrices = [slices[g-int(g > 6)] for g in OLD]
    for p in fields:
        assert all(p % d for d in range(2, isqrt(p)+1))
        assert rank(([x for r in a for x in r] for a in matrices), p) == 18
        rows = list(quadratic_rows(matrices, p))
        assert len(rows) == 315 and all(len(r) == 171 for r in rows)
        assert rank(rows, p) == 150


def test_identity(nodes=NODES):
    """Check the two coefficient identities used to exclude extra points."""
    e = list(reversed(polynomial([-t for t in nodes])))
    a, b, c, d = e[1:5]
    u, v = (sum(t**j for t in nodes) for j in (2, 4))
    expr = -a**3*c + a*a*b*b + a*a*d - b**3
    assert 8*expr == u*(a*a-u)**2 + 2*a*a*(u*u-v) > 0
    r = reductions(nodes)
    for t in nodes:
        f = [t*t, t, 1]
        g, h = (r[j][18:21] for j in (21, 22))
        det = sum(f[i]*(g[(i+1)%3]*h[(i+2)%3]-g[(i+2)%3]*h[(i+1)%3])
                  for i in range(3))
        assert det == c*c-b*d + t*(b*c-a*d) + t*t*(b*b-a*c) > 0


def main():
    slices = concrete()
    total, support = test_limit(slices)
    test_identity()
    test_quadratics(slices)
    print(f"Checked {total} entries, {support} nonzero, and both coefficient identities.")
    print("The 315 minor equations have rank 150 over F_101 and F_1009.")


if __name__ == "__main__":
    main()
