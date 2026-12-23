#!/usr/bin/env python3
"""Independent checker for Theorem 5 (E2), Lemmas 11-13 (T, R6, R) and the arithmetic of Corollary 7.

Written by an AI referee agent (not a human referee), independently of the author's C code (checkE2.c, testR.c).
The author added only the python -O guard, the assertions and the final line; the computations are unchanged.

Method (different from the author's Gosper enumeration of the sets of size N/2+1):
  * F(N,t) is computed exactly by a depth-first branch and bound over x = N, N-1, ..., 1 (include / exclude),
    carrying the subset-sum set as a Python big-integer bitmask truncated at t, pruning a branch as soon
    as t becomes a sum, and pruning when the current size plus the number of undecided elements cannot beat
    the best found. A witness set is returned and re-checked by a separate itertools-based subset-sum routine.
  * Lemmas R6, R, T are tested on every A subset of [1,M] containing M, by a DFS over subsets that carries the
    subset-sum bitmask (no truncation), for M in a stated range; every odd t in the lemma's range is tested.
  * The corollary's floor arithmetic is tested with exact Fractions over a grid of rational c and odd n.
Run: python3 independent_check_E2.py [NMAX] [MMAX]   (defaults 30 20)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys
from fractions import Fraction
from itertools import combinations
from math import floor

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30
MMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 20


def sums_slow(A):
    """All nonempty subset sums, by explicit combinations (independent of the bitmask code)."""
    A = list(A)
    out = set()
    for k in range(1, len(A) + 1):
        for c in combinations(A, k):
            out.add(sum(c))
    return out


def F_exact(N, t):
    """max |A|, A subset of [1,N], t not a nonempty subset sum. Returns (value, witness)."""
    mask_t = (1 << (t + 1)) - 1
    best = [0, ()]
    bit_t = 1 << t

    def dfs(x, S, chosen):
        # S: bitmask of subset sums including the empty sum 0, truncated to [0,t]
        if len(chosen) + x <= best[0]:
            return
        if x == 0:
            best[0] = len(chosen)
            best[1] = tuple(chosen)
            return
        S2 = (S | (S << x)) & mask_t
        if not (S2 & bit_t):
            chosen.append(x)
            dfs(x - 1, S2, chosen)
            chosen.pop()
        dfs(x - 1, S, chosen)

    dfs(N, 1, [])
    return best[0], best[1]


def check_E2():
    print("== Theorem E2: exact F(N,t), N even, t odd, N < t < 2N ==")
    ok = True
    exceptions = {}
    for N in range(2, NMAX + 1, 2):
        vals = {}
        for t in range(N + 1, 2 * N, 2):
            v, wit = F_exact(N, t)
            assert t not in sums_slow(wit) and len(wit) == v and all(1 <= a <= N for a in wit)
            vals[t] = v
        bad = {t: v for t, v in vals.items() if v != N // 2}
        assert all(v >= N // 2 for v in vals.values())
        if bad:
            exceptions[N] = bad
        print(f"N={N:2d}: t in [{N+1},{2*N-1}] odd -> F values {sorted(set(vals.values()))}; "
              f"exceptions to F=N/2: {bad if bad else 'none'}")
        if N >= 8 and bad:
            ok = False
    print("E2 (N>=8 incl. the brute-forced N=8):", "CONSISTENT" if ok else "COUNTEREXAMPLE")
    assert ok and exceptions == {4: {7: 3}, 6: {11: 4}}, exceptions
    return ok


def all_sets_with_max(M):
    """Yield (A as tuple, sums bitmask incl. 0) for every A subset of [1,M] with M in A."""
    stack = [(M - 1, (M,), 1 | (1 << M))]
    while stack:
        x, A, S = stack.pop()
        if x == 0:
            yield A, S
            continue
        stack.append((x - 1, A, S))
        stack.append((x - 1, A + (x,), S | (S << x)))


def check_lemmas():
    print(f"== Lemmas R6, R, T: every A in [1,M] with max A = M, 1 <= M <= {MMAX} ==")
    failR6, failR, failT = [], [], []
    counts = [0, 0, 0]
    for M in range(1, MMAX + 1):
        for A, S in all_sets_with_max(M):
            k = len(A)
            # odd t with 2M+1 <= t; R6 needs t+6 <= 4k, R needs t+5 <= 4k (t odd => same as t+6 unless 4k=t+5)
            t = 2 * M + 1
            while t + 5 <= 4 * k:
                inS = (S >> t) & 1
                if t + 6 <= 4 * k:
                    counts[0] += 1
                    if not inS:
                        failR6.append((M, t, A))
                counts[1] += 1
                if not inS and M >= 6:
                    failR.append((M, t, A))
                if not inS and M < 6 and len(failR) == 0:
                    pass
                t += 2
            if M % 2 == 1 and 2 * k >= M + 3:
                counts[2] += 1
                if not (S >> (2 * M + 1)) & 1 and M >= 7:
                    failT.append((M, A))
    print(f"R6 instances tested {counts[0]}, failures {len(failR6)} {failR6[:3]}")
    print(f"R  instances tested {counts[1]} (M>=6 counted for failures), failures {len(failR)} {failR[:3]}")
    print(f"T  instances tested {counts[2]} (M odd, M>=7 for failures), failures {len(failT)} {failT[:3]}")
    # claimed small-M exceptions
    exR = [(3, 7, (1, 2, 3)), (4, 11, (1, 2, 3, 4)), (5, 11, (1, 3, 4, 5))]
    for M, t, A in exR:
        s = sums_slow(A)
        print(f"claimed R exception M={M} t={t} A={A}: t+5<=4|A|? {t+5 <= 4*len(A)}, 2M+1<=t? {2*M+1 <= t}, "
              f"t avoided? {t not in s}")
    A = (1, 3, 4, 5)
    print(f"claimed T exception M=5 A={A}: |A|>=(M+3)/2? {2*len(A) >= 8}, 11 avoided? {11 not in sums_slow(A)}")
    # are there R failures at M<6 other than the listed ones? (informational)
    small = []
    for M in range(1, 6):
        for A, S in all_sets_with_max(M):
            t = 2 * M + 1
            while t + 5 <= 4 * len(A):
                if not (S >> t) & 1:
                    small.append((M, t, tuple(sorted(A))))
                t += 2
    print(f"all R failures with M<6: {small}")
    assert small == exR, small
    assert not (failR6 or failR or failT)
    return not (failR6 or failR or failT)


def check_corollary():
    print("== Corollary floor arithmetic: 1/2<c<1, n odd, n>=1/(2c-1), N=floor(cn) even => N < n < 2N ==")
    bad = 0
    tested = 0
    for q in range(2, 61):
        for p in range(q // 2 + 1, q):
            c = Fraction(p, q)
            if not (Fraction(1, 2) < c < 1):
                continue
            n0 = 1 / (2 * c - 1)
            for n in range(1, 400, 2):
                if n < n0:
                    continue
                N = floor(c * n)
                if N % 2:
                    continue
                tested += 1
                if not (N < n < 2 * N):
                    bad += 1
                    print("  fails:", c, n, N)
    print(f"tested {tested} (c,n) pairs, failures {bad}")
    # threshold max(1/(2c-1), 8/c) gives N >= 8
    bad8 = 0
    for q in range(2, 61):
        for p in range(q // 2 + 1, q):
            c = Fraction(p, q)
            for n in range(1, 400, 2):
                if n >= 1 / (2 * c - 1) and n >= 8 / c and floor(c * n) < 8:
                    bad8 += 1
    print(f"n >= max(1/(2c-1), 8/c) but floor(cn) < 8: {bad8} cases")
    # sharpness of 1/(2c-1): an n just below it with N even and n >= 2N?
    ex = []
    for q in range(2, 41):
        for p in range(q // 2 + 1, q):
            c = Fraction(p, q)
            for n in range(1, 400, 2):
                N = floor(c * n)
                if N >= 8 and N % 2 == 0 and n >= 2 * N:
                    ex.append((str(c), n, N))
                    break
    print(f"examples with n >= 2N (outside E2) all have n < 1/(2c-1)? "
          f"{all(n < 1/(2*Fraction(c)-1) for c,n,N in ex)}  (sample {ex[:3]})")
    assert bad == 0 and bad8 == 0 and tested > 0
    return bad == 0 and bad8 == 0


if __name__ == "__main__":
    a = check_lemmas()
    b = check_corollary()
    c = check_E2()
    assert a and b and c
    print(f"independent E2 check passed: even N <= {NMAX}, M <= {MMAX}, Cor. 7")
