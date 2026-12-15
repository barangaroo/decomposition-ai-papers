"""Exact polynomial and linear-algebra helpers (rational arithmetic only).

A polynomial is a dict mapping exponent tuples to Fractions.  The number of
variables is fixed per polynomial ring; a ring is described by a tuple of
variable names.  Nothing here uses floating point.
"""

from fractions import Fraction
from itertools import combinations, permutations


class Ring:
    def __init__(self, names):
        self.names = tuple(names)
        self.n = len(self.names)

    def var(self, name):
        e = [0] * self.n
        e[self.names.index(name)] = 1
        return {tuple(e): Fraction(1)}

    def const(self, c):
        c = Fraction(c)
        return {tuple([0] * self.n): c} if c else {}

    def vars(self):
        return [self.var(v) for v in self.names]


def add(*ps):
    out = {}
    for p in ps:
        for e, c in p.items():
            v = out.get(e, Fraction(0)) + c
            if v:
                out[e] = v
            else:
                out.pop(e, None)
    return out


def scale(p, c):
    c = Fraction(c)
    return {e: v * c for e, v in p.items()} if c else {}


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    out = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = tuple(a + b for a, b in zip(e1, e2))
            v = out.get(e, Fraction(0)) + c1 * c2
            if v:
                out[e] = v
            else:
                out.pop(e, None)
    return out


def power(p, k):
    out = None
    for _ in range(k):
        out = p if out is None else mul(out, p)
    return out


def lin(ring, coeffs):
    """Linear form sum c_i * x_i from a dict name -> coefficient (coefficient may be a polynomial)."""
    out = {}
    for name, c in coeffs.items():
        cp = c if isinstance(c, dict) else ring.const(c)
        out = add(out, mul(cp, ring.var(name)))
    return out


def diff(p, i):
    out = {}
    for e, c in p.items():
        if e[i]:
            f = list(e)
            f[i] -= 1
            out[tuple(f)] = out.get(tuple(f), Fraction(0)) + c * e[i]
    return {e: c for e, c in out.items() if c}


def subs_zero(p, i):
    """Set variable i to zero."""
    return {e: c for e, c in p.items() if e[i] == 0}


def drop_var(p, i):
    """Remove variable i (which must not occur) from the exponent tuples."""
    out = {}
    for e, c in p.items():
        assert e[i] == 0
        out[e[:i] + e[i + 1:]] = c
    return out


def min_degree_in(p, i):
    return min(e[i] for e in p) if p else None


def rank(rows):
    """Exact rank over Q by fraction Gaussian elimination."""
    m = [[Fraction(x) for x in r] for r in rows]
    if not m:
        return 0
    ncols = len(m[0])
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        for i in range(r + 1, len(m)):
            if m[i][c] != 0:
                f = m[i][c] / pv
                row_r = m[r]
                m[i] = [a - f * b for a, b in zip(m[i], row_r)]
        r += 1
        if r == len(m):
            break
    return r


def nullspace(rows, ncols):
    """Basis of the right nullspace over Q (reduced row echelon form)."""
    m = [[Fraction(x) for x in r] for r in rows]
    pivots = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        pivots.append(c)
        r += 1
        if r == len(m):
            break
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for f in free:
        v = [Fraction(0)] * ncols
        v[f] = Fraction(1)
        for i, pc in enumerate(pivots):
            v[pc] = -m[i][f]
        basis.append(v)
    return basis


def det_poly(matrix):
    """Determinant of a square matrix of polynomials (Leibniz expansion; small sizes only)."""
    n = len(matrix)
    total = {}
    for perm in permutations(range(n)):
        inv = sum(1 for a, b in combinations(range(n), 2) if perm[a] > perm[b])
        term = None
        for i in range(n):
            entry = matrix[i][perm[i]]
            if not entry:
                term = {}
                break
            term = entry if term is None else mul(term, entry)
        if term:
            total = add(total, scale(term, -1 if inv % 2 else 1))
    return total


def cubic_tensor(p, n):
    """Symmetric tensor T[i][j][k] = d^3 p / dx_i dx_j dx_k for a cubic p in the first n variables."""
    T = {}
    for i in range(n):
        di = diff(p, i)
        for j in range(n):
            dij = diff(di, j)
            for k in range(n):
                d = diff(dij, k)
                assert all(sum(e) == 0 for e in d)
                T[i, j, k] = sum(d.values(), Fraction(0))
    return T


def gradient_rank(p, n):
    """Rank of the span of the first partial derivatives (concise iff equal to n)."""
    grads = [diff(p, i) for i in range(n)]
    monos = sorted({e for g in grads for e in g})
    return rank([[g.get(e, Fraction(0)) for e in monos] for g in grads])


def center_equations(T, n):
    """Linear equations on M (n*n unknowns, M[a][b] at index n*a+b) for T(Mx,y,z) = T(x,My,z).

    (Mx)_a = sum_b M[a][b] x_b.  Condition for basis vectors e_j, e_k, e_l:
    sum_a M[a][j] T[a,k,l] - sum_a M[a][k] T[j,a,l] = 0.
    """
    rows = []
    for j, k in combinations(range(n), 2):
        for l in range(n):
            row = [Fraction(0)] * (n * n)
            for a in range(n):
                row[n * a + j] += T[a, k, l]
                row[n * a + k] -= T[j, a, l]
            rows.append(row)
    return rows


def center_dimension(p, n):
    T = cubic_tensor(p, n)
    return n * n - rank(center_equations(T, n))


def is_polynomial_in(p, i):
    return all(e[i] >= 0 for e in p)
