"""Exact rank of a projected exterior flattening for cubics F = H + x t^2.

Used in the proof that the coefficient p_2 of Ottaviani's degree-15 equation
along t^3 is not identically zero (Section "Six variables at ordinary border rank
eight", nonscalar center, rank-one case).

Linear forms (covariables) e_0,...,e_5 with t = e_0, x = e_5; W = span(e_0..e_4).
A symmetric tensor T = sum T_abc e_a (x) e_b (x) e_c is flattened to
    K(e_a^v (x) e_j ^ e_k) = sum_{b,c} T_abc e_b (x) (pi(e_c) ^ e_j ^ e_k),
pi(e_c) = e_c for c <= 4 and pi(e_5) = 0, a 60 x 60 matrix.  A single product
contributes rank at most 6, so rank > 48 forces ordinary border rank >= 9.

Checks (exact rational arithmetic, assertions):
 1. H0 with tensor entries T_012 = T_111 = T_223 = T_334 = T_144 = 1 (and all
    permutations), plus x t^2 with T_005 = 1: rank 51.
 2. A second quinary cubic H1 (35 integer entries) plus x t^2: rank 51.
 3. A sum of eight cubes of integer linear forms: rank <= 48 (sanity check of
    the bound 6 per product).
 4. The quinary cubic H1 alone has rank 45 (the maximum on the 45-dimensional
    quotient), H0 alone has rank 42 (H0 is a sum of seven cubes in the limit:
    its value of Ottaviani's equation is 0), and t^3 alone has rank 6.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys
import time
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations

N = 6
PAIRS = list(combinations(range(5), 2))
TRIPLES = list(combinations(range(5), 3))


def wedge_index(c, j, k):
    """Return (sign, index into TRIPLES) of e_c ^ e_j ^ e_k, or (0, None)."""
    idx = [c, j, k]
    if len(set(idx)) < 3:
        return 0, None
    sign = 1
    arr = idx[:]
    for i in range(3):
        for l in range(2 - i):
            if arr[l] > arr[l + 1]:
                arr[l], arr[l + 1] = arr[l + 1], arr[l]
                sign = -sign
    return sign, TRIPLES.index(tuple(arr))


def tensor_from_entries(entries):
    T = {}
    for key, val in entries.items():
        for p in set(permutations(key)):
            T[p] = T.get(p, 0) + 0  # ensure key exists
            T[p] = val
    return T


def flattening(T):
    rows = []
    for a in range(N):
        for (j, k) in PAIRS:
            out = [0] * (N * len(TRIPLES))
            for (aa, b, c), val in T.items():
                if aa != a or val == 0 or c == 5:
                    continue
                s, ti = wedge_index(c, j, k)
                if s:
                    out[b * len(TRIPLES) + ti] += s * val
            rows.append(out)
    return rows


def rank(rows):
    rows = [[Fraction(v) for v in r] for r in rows if any(r)]
    ncols = len(rows[0]) if rows else 0
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def add(T1, T2, scale=1):
    out = dict(T1)
    for k, v in T2.items():
        out[k] = out.get(k, 0) + scale * v
    return out


def cube_tensor(vec):
    T = {}
    for a in range(N):
        for b in range(N):
            for c in range(N):
                v = vec[a] * vec[b] * vec[c]
                if v:
                    T[(a, b, c)] = v
    return T


def main():
    start = time.time()
    xt2 = tensor_from_entries({(0, 0, 5): 1})
    H0 = tensor_from_entries({(0, 1, 2): 1, (1, 1, 1): 1, (2, 2, 3): 1,
                              (3, 3, 4): 1, (1, 4, 4): 1})
    r = rank(flattening(add(H0, xt2)))
    assert r == 51, r
    print("rank K(H0 + x t^2) =", r)

    vals = [17, 14, 10, 12, 10, 6, 18, 9, 4, 1, 8, 13, 14, 9, 17, 11, 13, 5,
            18, 2, 5, 7, 5, 18, 18, 7, 11, 18, 4, 3, 10, 14, 3, 17, 16]
    H1 = tensor_from_entries(dict(zip(combinations_with_replacement(range(5), 3), vals)))
    r = rank(flattening(add(H1, xt2)))
    assert r == 51, r
    print("rank K(H1 + x t^2) =", r)

    forms = [(1, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0),
             (0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1),
             (1, 1, 1, 1, 1, 1), (1, 2, 3, 4, 5, 6)]
    T8 = {}
    for f in forms:
        T8 = add(T8, cube_tensor(f))
    r = rank(flattening(T8))
    assert r <= 48, r
    print("rank K(sum of 8 cubes) =", r, "(<= 48)")

    r = rank(flattening(H1))
    assert r == 45, r
    r0 = rank(flattening(H0))
    assert r0 == 42, r0
    t3 = cube_tensor((1, 0, 0, 0, 0, 0))
    r6 = rank(flattening(t3))
    assert r6 == 6, r6
    print("rank K(H1) =", r, "; rank K(H0) =", r0, "; rank K(t^3) =", r6)
    print("ALL ASSERTIONS HOLD (%.2f s)" % (time.time() - start))


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print("ASSERTION FAILED:", exc)
        sys.exit(1)
