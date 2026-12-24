"""Small exact-arithmetic helpers (standard library only).

Polynomials are dicts {exponent tuple: Fraction}. Matrices are lists of lists of
Fraction. Every check in the verifiers uses these helpers; there is no floating
point anywhere.
"""
if not __debug__:
    raise SystemExit("Run without -O: verification requires assertions")
from fractions import Fraction
from itertools import product

F = Fraction


class Poly:
    __slots__ = ("n", "c")

    def __init__(self, n, coeffs=None):
        self.n = n
        self.c = {}
        if coeffs:
            for k, v in coeffs.items():
                v = F(v)
                if v != 0:
                    self.c[k] = self.c.get(k, F(0)) + v
            self.c = {k: v for k, v in self.c.items() if v != 0}

    @staticmethod
    def var(n, i):
        e = [0] * n
        e[i] = 1
        return Poly(n, {tuple(e): 1})

    @staticmethod
    def const(n, a):
        return Poly(n, {tuple([0] * n): a}) if a != 0 else Poly(n)

    def __add__(self, o):
        if not isinstance(o, Poly):
            o = Poly.const(self.n, F(o))
        r = dict(self.c)
        for k, v in o.c.items():
            r[k] = r.get(k, F(0)) + v
        return Poly(self.n, r)

    __radd__ = __add__

    def __neg__(self):
        return Poly(self.n, {k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + (-o if isinstance(o, Poly) else -F(o))

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, Poly):
            o = F(o)
            return Poly(self.n, {k: v * o for k, v in self.c.items()})
        r = {}
        for k1, v1 in self.c.items():
            for k2, v2 in o.c.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                r[k] = r.get(k, F(0)) + v1 * v2
        return Poly(self.n, r)

    __rmul__ = __mul__

    def __pow__(self, m):
        r = Poly.const(self.n, 1)
        for _ in range(m):
            r = r * self
        return r

    def is_zero(self):
        return not self.c

    def __eq__(self, o):
        return (self - o).is_zero()

    def diff(self, i):
        r = {}
        for k, v in self.c.items():
            if k[i] > 0:
                kk = list(k)
                kk[i] -= 1
                r[tuple(kk)] = r.get(tuple(kk), F(0)) + v * k[i]
        return Poly(self.n, r)

    def coeff_in(self, i, d):
        """Coefficient of x_i^d, as a polynomial in the remaining variables (x_i set to 0)."""
        r = {}
        for k, v in self.c.items():
            if k[i] == d:
                kk = list(k)
                kk[i] = 0
                r[tuple(kk)] = v
        return Poly(self.n, r)

    def min_deg_in(self, i):
        return min((k[i] for k in self.c), default=None)

    def subs_point(self, pt):
        tot = F(0)
        for k, v in self.c.items():
            t = v
            for a, e in zip(pt, k):
                if e:
                    t *= F(a) ** e
            tot += t
        return tot


def linear_form(n, coeffs):
    """sum coeffs[i] * x_i."""
    r = Poly(n)
    for i, a in enumerate(coeffs):
        if a:
            r = r + Poly.var(n, i) * F(a)
    return r


def monomials(n, d):
    out = []
    for e in product(range(d + 1), repeat=n):
        if sum(e) == d:
            out.append(e)
    return sorted(out, reverse=True)


def coeff_vector(p, mons):
    keys = set(p.c)
    assert keys <= set(mons), "polynomial has a monomial outside the given basis"
    return [p.c.get(m, F(0)) for m in mons]


def rank(M):
    M = [list(map(F, row)) for row in M]
    if not M:
        return 0
    rows, cols = len(M), len(M[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
        if r == rows:
            break
    return r


def nullspace(M):
    """Basis of {x : M x = 0} over Q."""
    M = [list(map(F, row)) for row in M]
    rows, cols = len(M), len(M[0])
    pivcols = []
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivcols.append(c)
        r += 1
    free = [c for c in range(cols) if c not in pivcols]
    basis = []
    for fc in free:
        v = [F(0)] * cols
        v[fc] = F(1)
        for i, pc in enumerate(pivcols):
            v[pc] = -M[i][fc]
        basis.append(v)
    return basis


def solve(M, b):
    """One solution of M x = b over Q (asserts solvable)."""
    A = [list(map(F, row)) + [F(bb)] for row, bb in zip(M, b)]
    rows, cols = len(A), len(A[0]) - 1
    pivcols = []
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = 1 / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * bb for a, bb in zip(A[i], A[r])]
        pivcols.append(c)
        r += 1
    for i in range(r, rows):
        assert A[i][cols] == 0, "linear system is inconsistent"
    x = [F(0)] * cols
    for i, pc in enumerate(pivcols):
        x[pc] = A[i][cols]
    return x


def matmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), F(0)) for j in range(len(B[0]))] for i in range(len(A))]


def det(M):
    M = [list(map(F, row)) for row in M]
    n = len(M)
    d = F(1)
    for c in range(n):
        piv = None
        for i in range(c, n):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            if f:
                M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return d


def inverse(M):
    n = len(M)
    A = [list(map(F, row)) + [F(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        piv = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        inv = 1 / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return [row[n:] for row in A]


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)
    print("  ok:", msg)
