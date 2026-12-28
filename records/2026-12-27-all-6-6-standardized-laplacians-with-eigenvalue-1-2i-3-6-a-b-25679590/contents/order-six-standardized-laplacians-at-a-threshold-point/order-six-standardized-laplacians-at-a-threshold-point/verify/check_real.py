"""Check the pentagon certificate with real 12x12 matrices and fraction-free elimination.

Writes v_j = x_j + i*sqrt(3)*y_j. For every leaf of certificate.json it forms the weighted
sum f of the available nonpositive forms (Sections 3.3 and 3.4 of the paper), builds four times
its symmetric Gram matrix from the values f(2e_i) and f(e_i+e_j), and checks that all twelve
leading principal minors are positive. The sign tables are read off from three explicit
point configurations, one for each set of ear centers. Python 3.10 or later, standard library.
Usage: python3 check_real.py [--base] [--mutate]
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from itertools import permutations, combinations
from pathlib import Path
import json
import sys


def norm(a):            # |x + i sqrt3 y|^2
    return a[0]**2 + 3*a[1]**2


def dot(a, b):          # Re(conj(a) b)
    return a[0]*b[0] + 3*a[1]*b[1]


def det(a, b):          # Im(conj(a) b) / sqrt3
    return a[0]*b[1] - a[1]*b[0]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def times_z3(a):        # 3 z a with z = 1 + 2i/sqrt3
    x, y = a
    return 3*x - 6*y, 3*y + 2*x


def linear(c, k, v):    # row k of A + i sqrt3 B applied to v
    a, b = c
    s = t = 0
    for (x, y), p, q in zip(v, a[k], b[k], strict=True):
        s += x*p - 3*y*q
        t += x*q + y*p
    return s, t


def six(c, v):
    """The six split forms 2(4S+-7X), 2(4S+-7Y), 2(S+-3Z) at v, in child order."""
    u, w = linear(c, 0, v), linear(c, 1, v)
    s = norm(u) + norm(w)
    r = norm(u) - norm(w)
    a = 2*dot(u, w)
    b = 2*det(u, w)
    assert r*r + a*a + 3*b*b == s*s
    return [2*(k*s + h*m*d) for d, k, m in ((r, 4, 7), (a, 4, 7), (b, 1, 3)) for h in (1, -1)]


def directions(t):
    """Sign table of order type t (ear centers {}, {0}, {0,1}) from explicit coordinates."""
    p = [(10*i, -10*i*i) for i in range(5)] + [[(20, -56), (14, -36), (8, -9)][t]]

    def area(i, j, k):
        return det(sub(p[i], p[j]), sub(p[i], p[k]))
    assert all(area(i, j, k) < 0 for i, j, k in combinations(range(5), 3))   # clockwise hull
    assert all(area(i, (i+1) % 5, 5) < 0 for i in range(5))                  # point 5 inside
    assert all(area(i, j, k) for i, j, k in combinations(range(6), 3))       # off the diagonals
    assert [i for i in range(5) if area((i-1) % 5, (i+1) % 5, 5) > 0] == list(range(t))
    return [(i, j, [k for k in range(6) if area(i, j, k) > 0])
            for i, j in permutations(range(6), 2)]


def evaluate(t, p):
    """The 30 forms F_ij (lexicographic order) and F_* at the point p."""
    out = []
    for i, j, inside in directions(t):
        w = times_z3(p[i])
        for k in inside:
            a, b = sub(p[i], p[k])
            w = sub(w, (3*a, 3*b))
        out.append(2*det(sub(p[i], p[j]), w))
    out.append(sum(norm(p[i]) - 3*norm(sub(p[i], p[(i+1) % 5])) for i in range(5)))
    return out


def positive(M):
    """Fraction-free (Bareiss) elimination; asserts every leading minor is positive."""
    previous = 1
    count = 0
    while M:
        pivot = M[0][0]
        assert pivot > 0, "nonpositive leading minor"
        count += 1
        row = M[0][1:]
        n = len(row)
        W = []
        for i in range(n):
            new = []
            for j in range(n):
                d, r = divmod(pivot*M[i+1][j+1] - row[i]*row[j], previous)
                assert r == 0
                new.append(d)
            W.append(new)
        M = W
        previous = pivot
    return count


PAIRS = [(i, j) for i in range(12) for j in range(i+1)]


def point(i, j):
    a = [int(k == i) + int(k == j) for k in range(12)]
    return list(zip(a[:6], a[6:]))


def leaf_matrices(t, tree):
    """Yield (path, 4 x Gram matrix) for every leaf of one tree; checks the tree's shape."""
    samples = [point(i, j) for i, j in PAIRS]
    initial = [evaluate(t, v) for v in samples]
    stack = [(tree, initial, ())]
    while stack:
        node, vals, path = stack.pop()
        if 'weights' in node:
            assert set(node) == {'weights'}
            w = node['weights']
            assert len(w) == 31 + len(path)
            assert all(type(a) is int and a >= 0 for a in w)
            f = {(i, j): sum(a*b for a, b in zip(w, z, strict=True))
                 for (i, j), z in zip(PAIRS, vals, strict=True)}
            M = [[0]*12 for _ in range(12)]
            for i, j in PAIRS:
                if i == j:
                    M[i][i] = f[i, i]
                else:
                    a, r = divmod(4*f[i, j] - f[i, i] - f[j, j], 2)
                    assert not r
                    M[i][j] = M[j][i] = a
            yield path, M
            continue
        assert set(node) == {'coeffs', 'children'} and len(node['children']) == 6
        C = node['coeffs']
        assert len(C) == 2 and all(len(a) == 2 for a in C)
        assert all(len(b) == 6 and all(type(i) is int for i in b) for a in C for b in a)
        more = [six(C, v) for v in samples]
        for i in reversed(range(6)):
            stack.append((node['children'][i], [z + [h[i]] for z, h in zip(vals, more, strict=True)],
                          path + (i,)))


def check(t, tree):
    leaves = minors = 0
    for _, M in leaf_matrices(t, tree):
        minors += positive(M)
        leaves += 1
    assert minors == 12*leaves
    return leaves, minors


def base():
    """The circulant with w_j = 1/3: 3 z v_j = 3(v_j - v_{j+1}) + (v_j - v_{j+2}) for v_j = 2 zeta^j."""
    p = [(2, 0), (1, -1), (-1, -1), (-2, 0), (-1, 1), (1, 1)]
    for i, v in enumerate(p):
        a, b = sub(v, p[(i+1) % 6])
        d = sub(v, p[(i+2) % 6])
        assert sub(times_z3(v), (3*a, 3*b)) == d
        assert det(d, (a, b)) > 0
    assert 2*16*3 + 49 < 49*3          # 32/49 + 1/3 < 1, the covering of Lemma 5, Section 3.4
    assert positive([[3, 1], [1, 2]]) == 2
    try:
        positive([[1, 2], [2, 1]])
        raise SystemExit("indefinite matrix accepted")
    except AssertionError:
        pass
    print("base: circulant eigenvector at w = 1/3 and elimination on 2x2 examples checked")


if __name__ == '__main__':
    base()
    if '--base' not in sys.argv:
        forest = json.loads(Path(__file__).with_name('certificate.json').read_text())
        assert len(forest) == 3
        if '--mutate' in sys.argv:
            forest[0]['weights'] = [0]*30 + [1]
        res = [check(t, n) for t, n in enumerate(forest)]
        assert [r[0] for r in res] == [1, 1, 26]
        print("REAL OK: leaves per order type (no ear, one ear, two adjacent ears) = 1, 1, 26;"
              f" {sum(r[1] for r in res)} leading minors of 12x12 integer matrices, all positive")
