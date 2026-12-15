"""Clean-room enumerator for primitive sums with one square (verifier's own code,
written without reading finite/).

Object.  Positive pairwise-coprime integers S, P, Q with
    S square,  P and Q perfect powers with exponents e(P), e(Q) >= 3,
    1/e(P) + 1/e(Q) < 1/2      (so the signature (2, e(P), e(Q)) is hyperbolic),
and one of the three orientations
    S + P = Q,   S + Q = P,   P + Q = S.
This is exactly the set of value-triples of primitive solutions of
x^2 + y^j = z^k with 1/2+1/j+1/k<1 over the integers (signs absorbed by the
orientation, odd exponents allow negative bases), with base 1 allowed
(1 = 1^e for every e, recorded as e = INF).

Here e(v) is the LARGEST e with v an e-th power; v is a j-th power iff j | e(v),
so testing the largest exponents is the same as testing every pair (j,k).

Two independent algorithms:
  pairs(N):   iterate over pairs of perfect powers (P,Q), test P+Q and |P-Q|
              for being a square (exact math.isqrt).
  brute(N):   iterate over squares x^2 < N and powers y^j < N, test x^2 +- y^j
              for being a perfect power with large enough exponent.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from math import gcd, isqrt
from fractions import Fraction as Fr

INF = 10 ** 9


def iroot(n, k):
    """floor(n**(1/k)) exactly."""
    if n < 2:
        return n
    x = int(round(n ** (1.0 / k)))
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def max_exp(v):
    """largest e with v a perfect e-th power (v>=2); 1 if none."""
    assert v >= 2
    best = 1
    for e in range(2, v.bit_length() + 1):
        r = iroot(v, e)
        if r ** e == v:
            best = e
    return best


def powers_upto(N, emin=3):
    """dict v -> max exponent, for all perfect powers 2<=v<N with max exponent >= emin
    ... plus v=1 with exponent INF."""
    d = {}
    e = 2
    while 2 ** e < N:
        b = 2
        while b ** e < N:
            v = b ** e
            d[v] = max(d.get(v, 0), e)
            b += 1
        e += 1
    # max exponent of b^e is e * (max exponent of b); the loop over all (b,e) already
    # records it because v = c^f with f maximal is visited at (c,f).
    out = {v: x for v, x in d.items() if x >= emin}
    out[1] = INF
    return out


def hyperbolic(e1, e2):
    a = Fr(0) if e1 >= INF else Fr(1, e1)
    b = Fr(0) if e2 >= INF else Fr(1, e2)
    return a + b < Fr(1, 2)


def is_square(n):
    if n <= 0:
        return False
    r = isqrt(n)
    return r * r == n


def canonical(S, P, Q):
    """key for a primitive sum: sorted triple of the three values with the
    relation implicit (largest = sum of other two)."""
    t = tuple(sorted((S, P, Q)))
    assert t[0] + t[1] == t[2]
    return t


def pairs(N, check_gcd=True, check_hyp=True):
    """all hits with max term < N via pairs of perfect powers, grouped by
    max exponent so that only hyperbolic exponent classes are paired
    (check_hyp=False pairs every class; used only in mutation tests)."""
    pw = powers_upto(N)
    byexp = {}
    for v, e in pw.items():
        byexp.setdefault(e, []).append(v)
    exps = sorted(byexp)
    hits = set()
    for a_i, e1 in enumerate(exps):
        for e2 in exps[a_i:]:
            if check_hyp and not hyperbolic(e1, e2):
                continue
            L1, L2 = byexp[e1], byexp[e2]
            same = e1 == e2
            for i, P in enumerate(L1):
                for Q in (L2[i + 1:] if same else L2):
                    if check_gcd and gcd(P, Q) != 1:
                        continue
                    s = P + Q
                    if s < N and is_square(s):
                        hits.add(canonical(s, P, Q))
                    dd = abs(Q - P)
                    if dd and is_square(dd):
                        hits.add(canonical(dd, P, Q))
    return hits


def powers_table_direct(N):
    """independent table: every b^e < N (e>=2) with its max exponent computed
    directly by max_exp; keeps those with max exponent >= 3, plus 1 -> INF."""
    out = {1: INF}
    b = 2
    while b * b < N:
        v = b * b
        while v < N:
            if v not in out:
                e = max_exp(v)
                if e >= 3:
                    out[v] = e
            v *= b
        b += 1
    return out


def brute(N, check_gcd=True):
    """second algorithm: iterate over squares x^2 < N and powers P, test the third
    value T in {S+P, S-P, P-S} against an independently built power table."""
    pw = powers_table_direct(N)
    hits = set()
    x = 1
    while x * x < N:
        S = x * x
        for P, eP in pw.items():
            if check_gcd and gcd(S, P) != 1:
                continue
            for T in (S + P, S - P, P - S):
                if T <= 0 or T >= N or T not in pw:
                    continue
                if not hyperbolic(eP, pw[T]):
                    continue
                if T == P:
                    continue
                hits.add(canonical(S, P, T))
        x += 1
    return hits


# The ten known primitive solutions (values), as listed e.g. in Darmon-Granville /
# Beukers' survey; used only as calibration hits, each re-verified arithmetically below.
KNOWN = [
    ((1, None), (2, 3), (3, 2)),          # 1^m + 2^3 = 3^2
    ((2, 5), (7, 2), (3, 4)),             # 2^5 + 7^2 = 3^4
    ((7, 3), (13, 2), (2, 9)),            # 7^3 + 13^2 = 2^9
    ((2, 7), (17, 3), (71, 2)),           # 2^7 + 17^3 = 71^2
    ((3, 5), (11, 4), (122, 2)),          # 3^5 + 11^4 = 122^2
    ((33, 8), (1549034, 2), (15613, 3)),  # 33^8 + 1549034^2 = 15613^3
    ((1414, 3), (2213459, 2), (65, 7)),   # 1414^3 + 2213459^2 = 65^7
    ((9262, 3), (15312283, 2), (113, 7)), # 9262^3 + 15312283^2 = 113^7
    ((17, 7), (76271, 3), (21063928, 2)), # 17^7 + 76271^3 = 21063928^2
    ((43, 8), (96222, 3), (30042907, 2)), # 43^8 + 96222^3 = 30042907^2
]


def known_triples():
    out = []
    for (a, ea), (b, eb), (c, ec) in KNOWN:
        A = 1 if a == 1 else a ** ea
        B, C = b ** eb, c ** ec
        assert A + B == C, (a, b, c)
        assert gcd(A, B) == 1
        out.append(tuple(sorted((A, B, C))))
    return out
