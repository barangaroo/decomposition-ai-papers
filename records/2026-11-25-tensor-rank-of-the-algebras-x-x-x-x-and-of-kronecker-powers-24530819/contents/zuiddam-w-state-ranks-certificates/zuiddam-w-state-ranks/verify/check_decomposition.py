#!/usr/bin/env python3
"""Exact check of a rank decomposition of the multiplication tensor of
A_{d,n} = F[x_1..x_n]/(x_1^d..x_n^d)  (d = 2 gives the W-state power W^{(x)n}).

Basis: monomials x^e, e in {0..d-1}^n, index i = sum_t e_t d^t.
Target: T[i][j][k] = 1 iff e(i) + e(j) = e(k) (componentwise, no entry >= d), else 0.
Certificate: JSON with "terms": [{"a": [...], "b": [...], "c": [...]}, ...]; entries are
integers, rational strings "p/q", or pairs [p, q] meaning p + q*sqrt(D) with D = "discriminant".
Checks sum_r a_r[i] b_r[j] c_r[k] == T[i][j][k] for every (i, j, k), in exact arithmetic.
Standard library only.

Usage: python3 check_decomposition.py CERT.json d n
"""
import json, sys
from fractions import Fraction as Fr


def parse(x):
    """Return (rational part, sqrt part) as Fractions."""
    if isinstance(x, list):
        return Fr(x[0]), Fr(x[1])
    return Fr(x), Fr(0)


def main(path, d, n):
    js = json.load(open(path))
    D = int(js.get('discriminant', 0))
    N = d ** n
    exps = [[(i // d ** t) % d for t in range(n)] for i in range(N)]
    index = {tuple(e): i for i, e in enumerate(exps)}
    terms = js['terms']
    A = [[parse(x) for x in t['a']] for t in terms]
    B = [[parse(x) for x in t['b']] for t in terms]
    C = [[parse(x) for x in t['c']] for t in terms]
    assert all(len(v) == N for M in (A, B, C) for v in M), "vector length != d^n"
    if D == 0:
        assert all(v[1] == 0 for M in (A, B, C) for vec in M for v in vec), "sqrt part without discriminant"

    def mul(p, q):
        return (p[0] * q[0] + D * p[1] * q[1], p[0] * q[1] + p[1] * q[0])

    bad = 0
    for i in range(N):
        for j in range(N):
            ab = [mul(A[r][i], B[r][j]) for r in range(len(terms))]
            live = [r for r in range(len(terms)) if ab[r] != (0, 0)]
            s = [k for k in range(N)]
            e = tuple(exps[i][t] + exps[j][t] for t in range(n))
            target_k = index.get(e)  # None if some exponent >= d
            for k in range(N):
                tot0 = tot1 = Fr(0)
                for r in live:
                    m = mul(ab[r], C[r][k])
                    tot0 += m[0]; tot1 += m[1]
                want = 1 if k == target_k else 0
                if tot0 != want or tot1 != 0:
                    bad += 1
    field = f"Q(sqrt({D}))" if D else ("Z (all coefficients integers)" if all(
        v[0].denominator == 1 for M in (A, B, C) for vec in M for v in vec) else "Q")
    print(f"{path.split('/')[-1]}: A_{{{d},{n}}}, rank {len(terms)}, field {field}, "
          f"{N**3} entries, mismatches {bad} -> {'PASS' if bad == 0 else 'FAIL'}")
    return bad == 0


if __name__ == '__main__':
    ok = main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
    sys.exit(0 if ok else 1)
