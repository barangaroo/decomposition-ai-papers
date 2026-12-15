#!/usr/bin/env python3
"""Independent check of Table 1, row 6b: R_{F_p}(F_p[y]/(y^3)) = 5 for p = 2, 3 (other primes can be passed as arguments).

Standalone (standard library only), exact integer arithmetic mod p, written separately from
the pillar modules. It proves both bounds by computation:
  upper bound: the 5-product formula c0 = a0b0, c1 = (a0+a1)(b0+b1) - a0b0 - a1b1,
               c2 = (a0+a2)(b0+b2) - a0b0 - a2b2 + a1b1 (valid over every commutative ring)
               is checked on all inputs mod p;
  lower bound: R <= 4 is excluded exhaustively. The tensor's three bilinear forms (slices
               S0, S1, S2, 3x3 matrices) span a 3-dimensional space S. Rank <= 4 means S lies in
               the span V of at most 4 rank-one matrices. If dim V = 3 then V = S; if dim V = 4 then
               V = S + <x> for some x not in S. The script enumerates every such V (one per
               1-dimensional subspace of M_3(F_p)/S) and checks that the rank-one matrices in V
               never span V.
Exit status 0 iff all assertions hold. Controls: the same search must succeed on F_p^3 (rank 3) and on F_p x F_p[eps]/(eps^2)
(rank 4, which exercises the dim V = 4 branch); otherwise the search would be vacuous.
"""
import itertools, sys

def slices_truncated(p):
    # c_k = sum_{i+j=k} a_i b_j for k = 0, 1, 2 ; slice S_k[i][j] = 1 iff i + j = k
    return [[[1 if i + j == k else 0 for j in range(3)] for i in range(3)] for k in range(3)]

def slices_split(p):
    return [[[1 if i == j == k else 0 for j in range(3)] for i in range(3)] for k in range(3)]

def slices_dual(p):
    # basis e1 = (1,0), e2 = (0,1), e = (0,eps) of F_p x F_p[eps]/(eps^2): e1e1=e1, e2e2=e2, e2e=ee2=e, ee=0
    T = [[[0]*3 for _ in range(3)] for _ in range(3)]
    T[0][0][0] = 1; T[1][1][1] = 1; T[2][1][2] = 1; T[2][2][1] = 1
    return T

def flat(M): return tuple(x for row in M for x in row)

def rank_mod_p(vectors, p):
    rows = [list(v) for v in vectors]; r = 0; ncols = len(rows[0]) if rows else 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [x * inv % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]; rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[r])]
        r += 1
    return r

def is_rank_one(v, p):
    M = [v[0:3], v[3:6], v[6:9]]
    if not any(x % p for x in v): return False
    for (a, b) in itertools.combinations(range(3), 2):
        for (c, d) in itertools.combinations(range(3), 2):
            if (M[a][c] * M[b][d] - M[a][d] * M[b][c]) % p: return False
    return True

def span_elements(basis, p):
    out = set()
    for coeffs in itertools.product(range(p), repeat=len(basis)):
        out.add(tuple(sum(c * b[i] for c, b in zip(coeffs, basis)) % p for i in range(9)))
    return out

def rank_at_most_4(slices, p):
    S = [flat(M) for M in slices]
    assert rank_mod_p(S, p) == 3
    Sset = span_elements(S, p)
    r1 = [v for v in Sset if is_rank_one(v, p)]
    if r1 and rank_mod_p(r1, p) == 3:
        return True
    seen = set()
    for x in itertools.product(range(p), repeat=9):
        if x in Sset: continue
        V = S + [x]
        key = frozenset(span_elements(V, p))
        if key in seen: continue
        seen.add(key)
        r1 = [v for v in key if is_rank_one(v, p)]
        if r1 and rank_mod_p(r1, p) == 4:
            return True
    return False

def check_formula(p):
    for a in itertools.product(range(p), repeat=3):
        for b in itertools.product(range(p), repeat=3):
            m1 = a[0]*b[0]; m2 = a[1]*b[1]; m3 = (a[0]+a[1])*(b[0]+b[1]); m4 = (a[0]+a[2])*(b[0]+b[2]); m5 = a[2]*b[2]
            c = [(a[0]*b[0]) % p, (a[0]*b[1]+a[1]*b[0]) % p, (a[0]*b[2]+a[1]*b[1]+a[2]*b[0]) % p]
            assert [m1 % p, (m3-m1-m2) % p, (m4-m1-m5+m2) % p] == c

if __name__ == "__main__":
    primes = [int(a) for a in sys.argv[1:]] or [2, 3]
    for p in primes:
        check_formula(p)
        assert rank_at_most_4(slices_split(p), p), "control: search failed to find rank 3 for F_p^3"
        assert rank_at_most_4(slices_dual(p), p), "control: search failed to find rank 4 for F_p x F_p[eps]/(eps^2)"
        assert not rank_at_most_4(slices_truncated(p), p), f"rank <= 4 found for F_{p}[y]/(y^3)"
        print(f"[OK] p={p}: R(F_{p}[y]/(y^3)) = 5 (5-product formula checked on all {p**6} inputs; rank <= 4 excluded; controls of rank 3 and 4 found)")
    print("ALL CHECKS SUCCEEDED")
