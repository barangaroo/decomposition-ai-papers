#!/usr/bin/env python3
"""Independent checker, written by an AI referee agent of the paper, for Theorem 2 (O), Lemma 10 (U), Proposition 3 and Corollary 4.
Usage: python3 independent_check.py [max odd N, default 31] [max odd n, default 45].
Method (different from the author's C, which enumerates (N+1)/2-subsets in increasing order):
  F(N,t) is computed EXACTLY (the maximum, not a yes/no at one size) by branch and bound,
  deciding elements in DECREASING order, subset sums kept as a Python big-int bitmask,
  with the pairing upper bound {y, t-y}. For N <= 15 an unrelated brute force over all 2^N
  subsets (set-based subset sums) cross-checks it.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys, itertools
from fractions import Fraction
from math import floor, ceil
sys.setrecursionlimit(10000)

def F_bb(N, t, lb=0):
    """exact max |A|, A subset [1,N], t not a subset sum (nonempty subsets; t>=1).
    lb: a size known to be attained (search only looks for larger); result is max(lb, true max) so lb must be valid."""
    full = (1 << (t + 1)) - 1
    best = [lb]
    def bound(x, c, R):
        # elements y in [1,x] still addable: bit t-y of R clear (and y<=t)
        cand = [y for y in range(1, min(x, t) + 1) if not (R >> (t - y)) & 1]
        s = set(cand); pairs = 0
        for y in cand:
            z = t - y
            if y < z and z in s: pairs += 1
        return c + len(cand) - pairs
    def rec(x, c, R):
        if c > best[0]: best[0] = c
        if x == 0: return
        if bound(x, c, R) <= best[0]: return
        if x <= t and not (R >> (t - x)) & 1:      # take x
            rec(x - 1, c + 1, (R | (R << x)) & full)
        rec(x - 1, c, R)                             # skip x
    rec(N, 0, 1)
    return best[0]

def F_brute(N, t):
    best = 0
    for mask in range(1 << N):
        k = bin(mask).count("1")
        if k <= best: continue
        A = [i + 1 for i in range(N) if mask >> i & 1]
        sums = {0}
        for a in A: sums |= {s + a for s in sums}
        if t not in sums: best = k
    return best

def sums_of(A):
    s = {0}
    for a in A: s |= {x + a for x in s}
    return s

out = []
def p(*a):
    line = " ".join(str(x) for x in a); print(line); out.append(line); sys.stdout.flush()

# 1. cross-check the two F methods
p("== 1. F_bb vs F_brute, all N<=15, N<t<=3N/2+2 ==")
bad = 0
for N in range(1, 16):
    for t in range(N + 1, (3 * N) // 2 + 3):
        if F_bb(N, t) != F_brute(N, t): bad += 1; p("MISMATCH", N, t)
p("mismatches:", bad)

# 2. Theorem O: odd N<=MAXN, every odd t in (N, (3N-1)/2], exact F
MAXN = int(sys.argv[1]) if len(sys.argv) > 1 else 31
p(f"== 2. exact F(N,t), odd N<={MAXN}, odd t, N<t<=(3N-1)/2 ==")
fails = 0
for N in range(3, MAXN + 1, 2):
    row = []
    for t in range(N + 2, (3 * N - 1) // 2 + 1, 2):
        u = t - N; f = F_bb(N, t); row.append(f"u={u}:F={f}")
        exp = (N - 1) // 2 if u >= 6 else None
        if exp is not None and f != exp: fails += 1; row[-1] += "!!FAIL"
        if u in (2, 4) and N >= 5 and f < (N + 1) // 2: fails += 1; row[-1] += "!!SHARP-FAIL"
    p(f"N={N}: " + " ".join(row))
p("Theorem O failures:", fails)

# 3. sharpness sets
p("== 3. sharpness sets A2 (t=N+2), A4 (t=N+4), odd 5<=N<=201 ==")
sb = 0
for N in range(5, 202, 2):
    for u, small in ((2, [1]), (4, [1, 2])):
        t = N + u
        A = sorted(set(small) | {(t - 1) // 2} | set(range((t + 3) // 2, N + 1)))
        ok = all(1 <= a <= N for a in A) and len(A) == (N + 1) // 2 and t not in sums_of(A)
        if not ok: sb += 1; p("SHARPNESS FAIL", N, u, A)
p("sharpness failures:", sb)

# 4. Lemma U exhaustively
p("== 4. Lemma U, all L with (S1),(S3), 3<=h<=16 ==")
lu_bad = 0; exc = []
for h in range(3, 17):
    for choice in itertools.product((0, 1), repeat=h - 1):
        L = [h] + [x if c == 0 else 2 * h - x for x, c in zip(range(1, h), choice)]
        S = sums_of(L)
        if 2 * h in S: continue
        d = min(L)
        if not all(2 * h + j in S for j in range(1, d + 1)):
            exc.append((h, sorted(L)))
            if not (h == 4 and sorted(L) == [2, 4, 5, 7]): lu_bad += 1
p("Lemma U exceptions found:", exc, " unexpected:", lu_bad)

# 5. Corollary arithmetic (exact rationals, no F needed)
p("== 5. Corollary hypotheses => Theorem E / Theorem O ranges (exact Fractions) ==")
cs = [Fraction(k, 1000) for k in range(667, 1000)] + [Fraction(2,3)+Fraction(1,10**6), Fraction(999999,10**6)]
ar_bad = 0; checked = 0
for c in cs:
    n0 = max(floor(4 / (1 - c)) + 1, ceil(2 / (3 * c - 2)))
    for n in range(n0 | 1, n0 + 4000, 2):
        if n < n0: continue
        N = floor(c * n); checked += 1
        if N % 2 == 0: ok = N + 1 <= n and 2 * n <= 3 * N and N >= 2
        else: ok = N + 6 <= n and 2 * n + 1 <= 3 * N
        if not ok: ar_bad += 1; p("ARITH FAIL", c, n, N)
p("corollary arithmetic: checked", checked, "pairs, failures", ar_bad)

# 6. Corollary by direct computation of f_c(n) for small odd n
p("== 6. direct f_c(n)=F(floor(cn),n) for odd n<=NMAX ==")
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 45
cfail = 0
for c in [Fraction(7,10), Fraction(18,25), Fraction(3,4), Fraction(4,5), Fraction(17,20), Fraction(9,10), Fraction(1)]:
    if c < 1:
        n0 = max(floor(4 / (1 - c)) + 1, ceil(2 / (3 * c - 2)))
    else: n0 = 1
    row = []
    for n in range(1, NMAX + 1, 2):
        N = floor(c * n); f = F_bb(N, n, N // 2); conj = N // 2  # lb = #evens, valid since n odd
        tag = "=" if f == conj else f"({f})"
        if n >= n0 and f != conj: cfail += 1; tag += "!!FAIL"
        row.append(f"{n}{tag}")
    p(f"c={c} n0={n0}: " + " ".join(row))
p("corollary direct failures (n>=n0):", cfail)
assert bad == 0 and fails == 0 and sb == 0 and lu_bad == 0 and ar_bad == 0 and cfail == 0
p("independent check passed: odd N <= %d, Lemma U, sharpness, Cor. 4" % MAXN)
