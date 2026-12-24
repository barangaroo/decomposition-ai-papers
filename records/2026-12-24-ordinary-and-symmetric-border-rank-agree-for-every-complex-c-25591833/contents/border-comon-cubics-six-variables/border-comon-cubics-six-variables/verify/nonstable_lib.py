"""Exact helpers for the nonstable cubic fourfolds (six variables).

Pure Python 3 standard library; all arithmetic is over the integers or over
finite fields used only to certify *full* rank (a nonzero minor modulo p is a
nonzero integer).  Rank deficiency is always certified over the integers.

Conventions.  A cubic in six variables x0..x5 is stored through its symmetric
polarization: a dict T with T[(i,j,k)] for sorted triples i<=j<=k, so that
F(x) = sum over all ordered (i,j,k) of T_ijk x_i x_j x_k.  The cube of the
linear form u = sum u_i x_i has entries u_i u_j u_k.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations, combinations_with_replacement
from math import gcd

N = 6
TRIPLES = tuple(combinations_with_replacement(range(N), 3))
QUADRICS = tuple(combinations_with_replacement(range(N), 2))
QUARTICS = tuple(combinations_with_replacement(range(N), 4))
QUARTIC_INDEX = {m: i for i, m in enumerate(QUARTICS)}


def ent(T, i, j, k):
    return T.get(tuple(sorted((i, j, k))), 0)


def add_cube(T, u, scale=1):
    """Return T + scale * u^3."""
    R = dict(T)
    for (i, j, k) in TRIPLES:
        R[(i, j, k)] = R.get((i, j, k), 0) + scale * u[i] * u[j] * u[k]
    return R


# ---------------------------------------------------------------- integer linear algebra
def _content_reduce(row):
    g = 0
    for x in row:
        if x:
            g = gcd(g, x)
    if g > 1:
        row = [x // g for x in row]
    return row


def exact_rank(rows):
    """Exact rank over Q of an integer matrix (fraction-free elimination)."""
    rows = [list(r) for r in rows if any(r)]
    if not rows:
        return 0
    ncols = len(rows[0])
    rank = 0
    pivot_rows = []
    for col in range(ncols):
        piv = None
        for idx, r in enumerate(rows):
            if r[col] != 0:
                piv = idx
                break
        if piv is None:
            continue
        p = rows.pop(piv)
        rank += 1
        new_rows = []
        pc = p[col]
        for r in rows:
            if r[col] != 0:
                rc = r[col]
                r = [pc * x - rc * y for x, y in zip(r, p)]
                r = _content_reduce(r)
                if any(r):
                    new_rows.append(r)
            else:
                new_rows.append(r)
        rows = new_rows
        if not rows:
            break
    return rank


def rank_mod_p(rows, p):
    rows = [[x % p for x in r] for r in rows]
    rank = 0
    ncols = len(rows[0]) if rows else 0
    r0 = 0
    for col in range(ncols):
        piv = None
        for idx in range(r0, len(rows)):
            if rows[idx][col]:
                piv = idx
                break
        if piv is None:
            continue
        rows[r0], rows[piv] = rows[piv], rows[r0]
        inv = pow(rows[r0][col], p - 2, p)
        rows[r0] = [(x * inv) % p for x in rows[r0]]
        for idx in range(len(rows)):
            if idx != r0 and rows[idx][col]:
                f = rows[idx][col]
                rows[idx] = [(x - f * y) % p for x, y in zip(rows[idx], rows[r0])]
        r0 += 1
        rank += 1
    return rank


def det_bareiss(M):
    """Exact integer determinant (Bareiss fraction-free elimination)."""
    A = [list(r) for r in M]
    n = len(A)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        akk = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            row_i = A[i]
            row_k = A[k]
            for j in range(k + 1, n):
                row_i[j] = (akk * row_i[j] - aik * row_k[j]) // prev
            row_i[k] = 0
        prev = akk
    return sign * A[n - 1][n - 1]


def nullspace_int(rows, ncols):
    """Integer basis of the right nullspace {q : rows q = 0} (exact, via Fractions)."""
    from fractions import Fraction
    A = [[Fraction(x) for x in r] for r in rows]
    pivcols = []
    r0 = 0
    for col in range(ncols):
        piv = None
        for i in range(r0, len(A)):
            if A[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r0], A[piv] = A[piv], A[r0]
        inv = 1 / A[r0][col]
        A[r0] = [x * inv for x in A[r0]]
        for i in range(len(A)):
            if i != r0 and A[i][col] != 0:
                f = A[i][col]
                A[i] = [x - f * y for x, y in zip(A[i], A[r0])]
        pivcols.append(col)
        r0 += 1
    free = [c for c in range(ncols) if c not in pivcols]
    basis = []
    for fcol in free:
        v = [Fraction(0)] * ncols
        v[fcol] = Fraction(1)
        for i, pc in enumerate(pivcols):
            v[pc] = -A[i][fcol]
        den = 1
        for x in v:
            den = den * x.denominator // gcd(den, x.denominator)
        w = [int(x * den) for x in v]
        basis.append(_content_reduce(w))
    return basis


# ---------------------------------------------------------------- concision and the degree-10 test
def contraction_rows(T):
    """6 x 21 matrix: row i, column (j<=k) holds T_ijk.  Its rank is the number
    of essential variables; its kernel is the space of apolar quadrics
    (contraction action), Jelisiejew's convention."""
    return [[ent(T, i, j, k) for (j, k) in QUADRICS] for i in range(N)]


def essential_variables(T):
    return exact_rank(contraction_rows(T))


def apolar_product_rows(T):
    apolar = nullspace_int(contraction_rows(T), len(QUADRICS))
    rows = []
    for x in range(len(apolar)):
        for y in range(x, len(apolar)):
            row = [0] * len(QUARTICS)
            for i, a in enumerate(apolar[x]):
                if not a:
                    continue
                for j, b in enumerate(apolar[y]):
                    if not b:
                        continue
                    m = tuple(sorted(QUADRICS[i] + QUADRICS[j]))
                    row[QUARTIC_INDEX[m]] += a * b
            rows.append(row)
    return apolar, rows


BIG_PRIME = 2305843009213693951  # 2^61 - 1


def degree_ten_status(T):
    """Return (essential variables, product rank).

    For a concise cubic (6 essential variables) the degree-ten invariant P
    vanishes iff the 120 products of the 15 apolar quadrics have rank < 120
    (Jelisiejew, Prop. 3.8 with the evaluation map (4), arXiv:1611.04345v2).
    Full rank is certified modulo a prime; deficiency is certified exactly."""
    ess = essential_variables(T)
    if ess < N:
        return ess, None
    apolar, rows = apolar_product_rows(T)
    assert len(apolar) == 15 and len(rows) == 120
    if rank_mod_p(rows, BIG_PRIME) == 120:
        return ess, 120
    return ess, exact_rank(rows)


def P_vanishes(T):
    ess, r = degree_ten_status(T)
    return ess < N or r < 120


def P_nonzero_certified(T):
    ess, r = degree_ten_status(T)
    return ess == N and r == 120


# ---------------------------------------------------------------- the projected flattening
PAIRS = tuple(combinations(range(5), 2))


def _wedge_sign(first, k, second):
    order = (*first, k, *second)
    inv = sum(1 for a in range(5) for b in range(a + 1, 5) if order[a] > order[b])
    return -1 if inv % 2 else 1


def flattening_form(T, u, ring_add=None, ring_mul=None, zero=0):
    """The symmetric 55 x 55 matrix of the projected flattening beta_{T,u},
    restricted to the complement C of the universal radical iota_u(Q_u).

    u: six integer coordinates of a linear form, not all zero.  Pivot p = last
    index with u_p != 0; quotient basis q_m = image of x_{R[m]} (R = indices
    != p), with pi(x_i) = u_p q_m for i = R[m] and pi(x_p) = -sum_m u_{R[m]} q_m.
    Basis of E: (a, (i<j)) <-> x_a^* (x) q_i ^ q_j.  Deleted coordinates:
    (R[k+1 mod 5], {k, k+1 mod 5}), k=0..4; on them iota_u(q_k) has the single
    nonzero coordinate +-u_p, so C is a complement of iota_u(Q_u).

    Entries may be integers or ring elements (ring_add/ring_mul supplied).
    Returns (basis list, matrix).
    """
    if ring_add is None:
        ring_add = lambda x, y: x + y
        ring_mul = lambda x, y: x * y
    p = max(i for i in range(N) if u[i] != 0)
    R = [i for i in range(N) if i != p]
    deleted = set()
    for k in range(5):
        m = (k + 1) % 5
        deleted.add((R[m], tuple(sorted((k, m)))))
    basis = [(a, pr) for a in range(N) for pr in PAIRS if (a, pr) not in deleted]
    assert len(basis) == 55
    # pi(x_c) as a vector in Q-coordinates
    pi = {}
    for c in range(N):
        vec = [0] * 5
        if c == p:
            for m in range(5):
                vec[m] = -u[R[m]]
        else:
            vec[R.index(c)] = u[p]
        pi[c] = vec
    n = len(basis)
    M = [[zero] * n for _ in range(n)]
    for r in range(n):
        a, first = basis[r]
        for col in range(r, n):
            b, second = basis[col]
            if set(first) & set(second):
                continue
            k = next(k for k in range(5) if k not in first and k not in second)
            sign = _wedge_sign(first, k, second)
            val = zero
            for c in range(N):
                coef = pi[c][k]
                if coef == 0:
                    continue
                t = T(a, b, c) if callable(T) else ent(T, a, b, c)
                if t == 0 or t is zero:
                    continue
                val = ring_add(val, ring_mul(sign * coef, t))
            M[r][col] = val
            M[col][r] = val
    return basis, M


def flattening_rank_is_55(T, u, primes=(BIG_PRIME, 1000000007)):
    """Certify rank 55 (hence ordinary border rank >= 10) by a nonzero minor mod p."""
    _, M = flattening_form(T, u)
    return any(rank_mod_p(M, p) == 55 for p in primes)
