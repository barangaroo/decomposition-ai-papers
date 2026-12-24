#!/usr/bin/env python3
"""Exhaustive checks of the lemmas behind Theorem 8 (Section 7 of the paper), run from verify/.

Names as in the paper: S = Lemma 18, NA = Lemma 19, Te = Lemma 20, To = Lemma 21, Q = Lemma 22.
  S   for 3 <= h <= 14: every L in [1,2h-1] with 1, h in L, one element of each pair {x,2h-x} (1 <= x < h)
      and 2h not a subset sum contains [h+1, 2h-2].
  NA  for odd N in [13,25]: every A in [1,N] with N in A and |A| = (N+1)/2 has every odd t with
      N+6 <= t <= 2N-1 as a subset sum; at N = 11 it fails exactly for t = 17, 19, 21, and for each of
      these t the only avoiding 6-element subset of [1,11] is the one named in the paper (all 462 enumerated).
  Step 4 of NA for odd N in [13,33]: for every h with N+1 <= 4h <= 2N-2 and every L as in Step 1 of
      the proof (h in L, one element of each pair, 2h not a sum of L), other than the exceptional L,
      t = N+2h is a subset sum of L u [2h+1, m] u {N}, m = (t-1)/2.
  Te  for even M in [10,28]: every A in [1,M] with M in A and |A| = M/2+1 has 2M+1 as a subset sum;
      at M = 8 it fails.
  To  for odd M in [13,25]: every A in [1,M] with M in A and |A| = (M+3)/2 has 2M+3 as a subset sum.
  Q   for odd N in [11,27]: every A in [1,N-1] with |A| = (N+1)/2 has 2N-1 as a subset sum
      (the paper uses N >= 15).
It suffices to test sets of exactly the stated size, since a larger set (with the same maximum) contains one.
Each success line is printed only after the assertions above it; the last line is "failures = 0".
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools


def avoid_count(top, t, k, fixed=None):
    """Number of A in [1,top] with |A| = k (containing `fixed` if given) whose subset sums miss t.
    Descending depth-first search with a bitset of the subset sums up to t."""
    mask, tb = (1 << (t + 1)) - 1, 1 << t
    cnt = [0]

    def go(x, need, S):
        if need == 0:
            cnt[0] += 1
            return
        if x < need:
            return
        if x != fixed:
            S2 = (S | (S << x)) & mask
            if not S2 & tb:
                go(x - 1, need - 1, S2)
        go(x - 1, need, S)

    if fixed is None:
        go(top, k, 1)
    else:
        go(top, k - 1, (1 | (1 << fixed)) & mask)
    return cnt[0]


def admissible(h):
    """All L in [1,2h-1] with h in L, one element of each pair {x,2h-x} (1 <= x < h), 2h not a sum."""
    for choice in itertools.product((0, 1), repeat=h - 1):
        L = sorted([h] + [x if c == 0 else 2 * h - x for x, c in zip(range(1, h), choice)])
        S = 1
        for a in L:
            S |= S << a
        if not (S >> (2 * h)) & 1:
            yield L, S


failures = 0

# ---- Lemma S ----
nS = 0
for h in range(3, 15):
    for L, S in admissible(h):
        if 1 in L:
            nS += 1
            if not set(range(h + 1, 2 * h - 1)) <= set(L):
                failures += 1
                print("LEMMA S FAILS", h, L)
assert failures == 0 and nS > 0
print(f"S: 3 <= h <= 14, {nS} admissible sets L containing 1, each contains [h+1, 2h-2]")

# ---- Lemma NA ----
nNA = 0
for N in range(13, 26, 2):
    for t in range(N + 6, 2 * N, 2):
        c = avoid_count(N, t, (N + 1) // 2, fixed=N)
        nNA += 1
        if c:
            failures += 1
            print("LEMMA NA FAILS", N, t, c)
fail11 = [t for t in range(17, 22, 2) if avoid_count(11, t, 6, fixed=11)]
assert failures == 0 and fail11 == [17, 19, 21], fail11
# The avoiding sets at N = 11 named in the paper: enumerate all 6-element subsets of [1,11] (462 of them).
def avoids_t(A, t):
    S = 1
    for a in A:
        S |= S << a
    return not (S >> t) & 1


all11 = {t: sorted(A for A in itertools.combinations(range(1, 12), 6) if avoids_t(A, t)) for t in (17, 19, 21)}
assert all11 == {17: [(1, 3, 4, 7, 8, 11)], 19: [(2, 4, 5, 7, 9, 11)], 21: [(3, 5, 6, 8, 9, 11)]}, all11
assert all(avoid_count(11, t, 6) == 1 and avoid_count(11, t, 6, fixed=11) == 1 for t in (17, 19, 21))
print(f"NA: odd N in [13,25], {nNA} pairs (N,t), no avoiding set containing N; at N = 11 it fails for t = 17, 19, 21, "
      "where the only 6-element avoiding sets in [1,11] are {1,3,4,7,8,11}, {2,4,5,7,9,11}, {3,5,6,8,9,11}")

# ---- Step 4 of Lemma NA (the final representation of t) ----
nC = 0
for N in range(13, 34, 2):
    for h in range((N + 1 + 3) // 4, (N - 1) // 2 + 1):
        t, m = N + 2 * h, (N + 2 * h - 1) // 2
        for L, S in admissible(h):
            if h == 4 and L == [2, 4, 5, 7]:
                continue                       # the exception of Lemma U, excluded in Step 3
            A = L + list(range(2 * h + 1, m + 1)) + [N]
            assert len(A) == len(set(A)) == (N + 1) // 2 and max(A) == N
            S2 = 1
            for a in A:
                S2 |= S2 << a
            nC += 1
            if not (S2 >> t) & 1:
                failures += 1
                print("STEP 4 FAILS", N, h, L)
assert failures == 0 and nC > 0
print(f"Step 4 of NA: odd N in [13,33], {nC} configurations (N,h,L), t is a subset sum in each")

# ---- Lemma Te ----
nTe = 0
for M in range(10, 29, 2):
    nTe += 1
    if avoid_count(M, 2 * M + 1, M // 2 + 1, fixed=M):
        failures += 1
        print("LEMMA Te FAILS", M)
assert failures == 0 and avoid_count(8, 17, 5, fixed=8) > 0
print(f"Te: even M in [10,28] ({nTe} values), no avoiding set; it fails at M = 8 (t = 17)")

# ---- Lemma To ----
nTo = 0
for M in range(13, 26, 2):
    nTo += 1
    if avoid_count(M, 2 * M + 3, (M + 3) // 2, fixed=M):
        failures += 1
        print("LEMMA To FAILS", M)
assert failures == 0
print(f"To: odd M in [13,25] ({nTo} values), no avoiding set")

# ---- Lemma Q ----
nQ = 0
for N in range(11, 28, 2):
    nQ += 1
    if avoid_count(N - 1, 2 * N - 1, (N + 1) // 2):
        failures += 1
        print("LEMMA Q FAILS", N)
assert failures == 0
print(f"Q: odd N in [11,27] ({nQ} values), no set in [1,N-1] of size (N+1)/2 avoids 2N-1")
print("failures =", failures)
assert failures == 0
