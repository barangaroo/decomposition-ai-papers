"""Shared exact linear algebra and tensor helpers (standard library only)."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from itertools import combinations
from math import gcd

PAIRS = tuple(combinations(range(5), 2))
TRIPLES = tuple(combinations(range(5), 3))


def rank_rational(rows):
    """Rank over Q of an integer matrix: fraction-free elimination with primitive rows."""
    rows = [list(r) for r in rows if any(r)]
    if not rows:
        return 0
    r = 0
    ncols = len(rows[0])
    for j in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        a = rows[r][j]
        for i in range(r + 1, len(rows)):
            b = rows[i][j]
            if b:
                new = [a * x - b * y for x, y in zip(rows[i], rows[r])]
                d = gcd(*new)
                rows[i] = [x // d for x in new] if d > 1 else new
        r += 1
        if r == len(rows):
            break
    return r


def rank_mod_p(rows, p):
    """Rank over GF(p) by plain Gaussian elimination (different code path from rank_rational)."""
    m = [[x % p for x in r] for r in rows]
    rank, ncols = 0, len(m[0]) if m else 0
    for j in range(ncols):
        piv = next((i for i in range(rank, len(m)) if m[i][j]), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = pow(m[rank][j], p - 2, p)
        m[rank] = [(x * inv) % p for x in m[rank]]
        for i in range(len(m)):
            if i != rank and m[i][j]:
                c = m[i][j]
                m[i] = [(x - c * y) % p for x, y in zip(m[i], m[rank])]
        rank += 1
    return rank


def projected_map(tensor, proj):
    """Matrix of K_{T,u}: V* (x) L^2 C^5 -> V (x) L^3 C^5,  e_a* (x) w  |->  sum_b e_b (x) (pi(T(a,b,.)) ^ w).

    tensor(a,b,c) gives T_abc for a,b,c in 0..5; proj is the 5x6 integer matrix of pi: C^6 -> C^5,
    so pi(T(a,b,.)) has k-th coordinate sum_c proj[k][c] T_abc.  Rows: (b, triple); columns: (a, pair).
    """
    rows = [[0] * 60 for _ in range(60)]
    for a in range(6):
        for b in range(6):
            vec = [sum(proj[k][c] * tensor(a, b, c) for c in range(6)) for k in range(5)]
            for m, pair in enumerate(PAIRS):
                for k in range(5):
                    if k in pair or not vec[k]:
                        continue
                    triple = tuple(sorted((k,) + pair))
                    sign = (-1) ** sum(i < k for i in pair)
                    rows[10 * b + TRIPLES.index(triple)][10 * a + m] += sign * vec[k]
    return rows


def coordinate_projection(killed):
    """pi: C^6 -> C^5 killing e_killed and keeping the other basis vectors in increasing order."""
    keep = [c for c in range(6) if c != killed]
    return [[1 if c == keep[k] else 0 for c in range(6)] for k in range(5)]


# pi fixes e_0..e_4 and sends e_5 to (1,2,3,4,5); its kernel is spanned by (-1,-2,-3,-4,-5,1).
SPECIAL_PROJECTION = [[1 if c == k else 0 for c in range(5)] + [k + 1] for k in range(5)]
SPECIAL_KERNEL = (-1, -2, -3, -4, -5, 1)
